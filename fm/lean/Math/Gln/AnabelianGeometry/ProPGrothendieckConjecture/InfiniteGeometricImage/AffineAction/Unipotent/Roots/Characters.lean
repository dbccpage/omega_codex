import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.FaithfulCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootHomomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.BracketOfLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Module
open scoped Classical
theorem isNilpotent_map_zpow_sub_one {K R : Type} [Group K] [Ring R] (f : K →* R) {k} (h : IsNilpotent (f k - 1)) (j : ℤ) : IsNilpotent (f (k ^ j) - 1) := by
  have a : ∀ i j : ℤ, Commute (f (k ^ i)) (f (k ^ j) - 1) := fun i j => ((Commute.zpow_zpow_self k i j).map f).sub_right (.one_right _)
  have b : ∀ i : ℤ, Commute (f (k ^ i)) (f k - 1) := fun i => by simpa using a i 1
  have c : ∀ i j : ℤ, Commute (f (k ^ j) - 1) (f (k ^ i) * (f k - 1)) := fun i j => (a i j).symm.mul_right ((b j).sub_left (.one_left _))
  refine j.induction_on (by simp) (fun j i => ?_) fun j i => ?_
  · convert (c j j).isNilpotent_add i ((b _).isNilpotent_mul_left h) using 1
    rw [zpow_add_one, map_mul]; noncomm_ring
  convert (c (-j - 1) _).isNilpotent_sub i ((b _).isNilpotent_mul_left h) using 1
  rw [mul_sub, ← map_mul, ← zpow_add_one]; simp
set_option maxHeartbeats 400000 in
theorem auxiliary_statement_of_inputs (t0 : F.T0) (rt : SO.U.UnipotentRoots) : RootsAreHomomorphisms := by
  intro p _ Y G s q U mo ju sm _ _ _ _ cU D le B st ne hD
  have vp : ∀ k ∈ G, SO.U.PrimePowerUnipotentOnLayers k := fun k m => virtuallyUnipotent_of_forall_characteristic (sm k m).1 (bracketOfLogarithms_of_Ju ju (sm · · |>.1) k m)
  obtain ⟨ψ, cψ, kψ⟩ := exists_continuous_character_ker_eq st cU.1
  have fa : ∀ {B' : Subgroup Y.Q} {θ : U →* ℂ_[p]}, (∀ y, θ y = 1 ↔ y.1 ∈ B') → ∀ {a b : U}, θ a = θ b ↔ (a⁻¹ * b).1 ∈ B' := fun {_ θ} k a b => Iff.trans
    ⟨fun e => by rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one], fun e => by rw [← mul_inv_cancel_left a b, map_mul, e, mul_one]⟩ (k _)
  have b1 : B.subgroupOf U ≤ ψ.ker := fun y => (kψ y).2
  have n1 : ψ ≠ 1 := fun e => ne (le_antisymm (fun y m => ((st y).1 m).1) fun y m => (kψ ⟨y, m⟩).1 (by rw [e]; rfl))
  have un : VirtuallySolubleAction.IsUnipotentOnCocycles ⁅D, D⁆ ψ := by
    obtain ⟨⟨i, E, _, _, _, _, κ, c, rfl⟩, -⟩ := mo
    have cy : ∀ y, Continuous (κ · y) := fun y => c.comp (.prodMk_left y)
    have nI : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
    have cI : IsClosed ((In Y).comap κ : Set E) := by
      convert isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun y => isClosed_eq (show Continuous fun z : E × Y.Q => z.2 * y * z.2⁻¹ by fun_prop) ((cy y).comp continuous_fst)) using 1
      exact Set.ext fun e => ⟨fun ⟨q, h⟩ => ⟨(e, q), Set.mem_iInter.2 (DFunLike.congr_fun h), rfl⟩, by rintro ⟨z, h, rfl⟩; exact ⟨z.2, MulEquiv.ext (Set.mem_iInter.1 h)⟩⟩
    let H := (D.comap κ).topologicalClosure
    have : CompactSpace (H ⊔ (In Y).comap κ :) := isCompact_iff_compactSpace.1 (by rw [Subgroup.mul_normal]; exact (Subgroup.isClosed_topologicalClosure _).isCompact.mul cI.isCompact)
    have l : D ≤ H.map κ := fun k m => by obtain ⟨e, rfl⟩ := le m; exact ⟨e, Subgroup.le_topologicalClosure _ m, rfl⟩
    have l' := sup_le (H.map_le_range κ) i
    obtain ⟨h, x, f, -, b⟩ := C.exists_surface_generators_dual_basis Y cU.1
    refine fun k m => t0 p Y (H.map κ) U B cU.1 st ⟨le_sup_right, _, _, _, inferInstance, this, κ.comp (Subgroup.subtype _), c.comp (continuous_subtype_val.prodMap continuous_id), by
      rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_sup, Subgroup.map_comap_eq_self i]⟩ (isVirtuallySolubleOnLayers_of_forall_mem (fun k m => (sm k (l' m)).1.1) fun k m => vp k (l' m)) ?_ ψ cψ b1 k (Subgroup.commutator_mono l l m)
    rintro _ ⟨e, m, rfl⟩
    have ke := fun e => C.Ke_of_Cr cU (sm _ ⟨e, rfl⟩).1.1
    exact ⟨(sm _ ⟨e, rfl⟩).1, ⟨(sm _ ⟨e, rfl⟩).1.1, fun y => ⟨(ke e).2 y, fun u => (kψ (⟨_, ((ke e).2 y).2 u⟩ * (⟨y, u⟩ : U)⁻¹)).1 (Set.mem_setOf.1 <| closure_minimal (s := D.comap κ) (t := {e | ψ (⟨_, ((ke e).2 y).2 u⟩ * (⟨y, u⟩ : U)⁻¹) = 1})
      (fun e m => (kψ _).2 (((hD _ m).1.2 y).2 u)) (isClosed_eq (cψ.comp (((cy y).subtype_mk _).mul continuous_const)) continuous_const) m)⟩⟩, _, _, Eo_pb_sub_one_pow_of_matrix b (sm _ ⟨e, rfl⟩).1.1 (ke e)
      (closure_minimal (t := {e | (C.mx f _ (κ e) - 1) ^ _ = 0}) (fun e m => (hD _ m).2.elim fun _ g => F.t0_nil b (sm _ ⟨e, rfl⟩).1.1 (ke e) g)
        (isClosed_eq (((continuous_matrix fun i j => (b.1 i).1.1.comp (cy _)).sub continuous_const).pow _) continuous_const) m), rfl⟩
  let ρ (k : D) (y : U) : U := ⟨_, ((hD k k.2).1.2 y).1.2 y.2⟩
  have H := fun (k : D) θ c b => cocycles_finite_and_stable_of_character (ψ := θ) cU.1 (hD k k.2).1 c b
  have nl : ∀ {θ : U →* ℂ_[p]} {κ A}, IsActionOnCohomology θ κ A → ∀ n (c : ContinuousTwistedCocycles θ), ∃ c' : ContinuousTwistedCocycles θ, c'.1 = (fun d => d ∘ κ - d)^[n] c.1 ∧ ((A - 1) ^ n) (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' := fun {θ κ A} o n => n.rec (fun c => ⟨c, rfl, rfl⟩) fun n ih c => by
    obtain ⟨d, u, v⟩ := o c
    exact (ih (d - c)).imp fun _ w => ⟨w.1.trans (congrArg _ (congrArg (· - c.1) u)), by rw [pow_succ, End.mul_apply, LinearMap.sub_apply, v]; exact w.2⟩
  have nl' : ∀ {θ : U →* ℂ_[p]} [Module.Finite ℂ_[p] (ContinuousTwistedCocycles θ)] {κ A}, IsActionOnCohomology θ κ A → (∀ c ∈ ContinuousTwistedCocycles θ, ∃ n, (fun d => d ∘ κ - d)^[n] c = 0) → IsNilpotent (A - 1) := fun o h => End.isNilpotent_iff_of_finite.2 fun x => x.inductionOn fun c =>
    (h c.1 c.2).imp fun n e => (nl o n c).elim fun d w => w.2.trans (congrArg _ (Subtype.ext (w.1.trans e) : d = 0))
  have := (H 1 ψ cψ b1).1
  let σ : D →* End ℂ_[p] (IR.TwistedFirstCohomology ψ) := ⟨⟨fun k => Submodule.mapQ _ _ ((LinearMap.funLeft _ _ (ρ k⁻¹)).restrict (H k⁻¹ ψ cψ b1).2.2) fun c m => show c.1 ∘ ρ k⁻¹ ∈ TwistedCoboundaries ψ from (comp_eq_of_mem_Bc (H _ ψ cψ b1).2.1 m).symm ▸ m,
    Submodule.linearMap_qext _ rfl⟩, fun _ _ => Submodule.linearMap_qext _ rfl⟩
  have on : ∀ k, IsActionOnCohomology ψ (ρ k⁻¹) (σ k) := fun k c => ⟨_, rfl, rfl⟩
  obtain ⟨χ, hχ⟩ := (triangular_characters_and_derivedSeries_le_ker _ _ σ rfl).1 fun c m => nl' (on c) (un _ (inv_mem (D.map_subtype_commutator.le ⟨c, m, rfl⟩)) _ fun _ => rfl)
  choose r t ht using fun k : D => (hD k k.2).2.elim fun N g => rt p Y U B k N cU.1 st (hD k k.2).1 g (vp k (le k.2))
  choose e he using fun k : D => exists_equiv_of_prod_sub_eq fun a => (hχ k⁻¹ a).symm.trans (ht k _ ψ _ a (fun _ => rfl) cψ n1 b1 (on k⁻¹))
  generalize finrank ℂ_[p] (IR.TwistedFirstCohomology ψ) = n at χ e he
  obtain ⟨c, h1, h2⟩ : ∃ c : D → Fin n → U, (∀ k, SO.U.HasRootsOnCharacters U k.1 B (c k)) ∧ ∀ k k' i, ψ (c k i * c k' i) = ψ (c (k * k') i) := ⟨fun k i => t k (e k i), fun k k' θ A a u v w x y =>
    (ht k k' θ A a u v w x y).trans (Equiv.prod_comp (e k) fun i => a - θ (t k i)).symm, fun k k' i => by rw [map_mul, he, he, he, mul_inv_rev, map_mul, mul_comm]⟩
  refine ⟨n, n.factorial, c, n.factorial_ne_zero, fun k => ⟨h1 k, fun k' i => (fa kψ).1 (h2 ..), fun B' l st' => ⟨fun m θ cθ b k' z κ w d u => ?_, fun m i => ?_⟩, fun τ nm cτ τB => ?_⟩⟩
  · have b' := (Subgroup.comap_mono l).trans b
    obtain ⟨f, g1, g2⟩ := H k θ cθ b'
    let K : D →* End ℂ_[p] (ContinuousTwistedCocycles θ) := ⟨⟨fun k => (LinearMap.funLeft _ _ (ρ k⁻¹)).restrict (H k⁻¹ θ cθ b').2.2, rfl⟩, fun _ _ => rfl⟩
    have it : ∀ k n (d : ContinuousTwistedCocycles θ), (((K k⁻¹ - 1) ^ n) d).1 = (fun d => d ∘ ρ k - d)^[n] d.1 := fun k n d => by rw [End.pow_apply]; exact Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) n d
    have : IsNilpotent (K k⁻¹ - 1) := End.isNilpotent_iff_of_finite.2 fun d => by
      by_cases o : θ = 1
      · obtain ⟨N, j, g, -⟩ := (hD k k.2).2
        obtain ⟨f, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ cU.1 (mem_Zc_iff_continuous_cocycle.1 d.2).1 (by simpa [o] using (mem_Zc_iff_continuous_cocycle.1 d.2).2)
        refine ⟨j, Subtype.ext ((it ..).trans ?_)⟩
        rw [show d.1 = f ∘ Subtype.val from funext fun y => (l2 y).symm, ← Function.Semiconj.iterate_right (f := fun d : Y.Q → ℂ_[p] => d ∘ (Subtype.val : U → Y.Q)) (ga := ⇑(pb k.1 - 1)) (fun _ => rfl) j f, ← End.pow_apply, g f l1]; rfl
      obtain ⟨A, a⟩ := exists_induced_cohomology_operator g2 g1
      have z := A.aeval_self_charpoly
      rw [show A.charpoly = (Polynomial.X - 1) ^ n from Polynomial.funext fun x => by
        rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one, h1 k _ θ A x (fun _ => rfl) cθ o b' a]; simp [show ∀ i, θ (c k i) = 1 from fun i => b (m i)], map_pow, map_sub, Polynomial.aeval_X, map_one] at z
      obtain ⟨d', x, y⟩ := nl a n d
      exact ⟨n + 1, Subtype.ext ((it ..).trans ((Function.iterate_succ_apply' ..).trans (x ▸ sub_eq_zero.2 (comp_eq_of_mem_Bc g1 ((Submodule.Quotient.mk_eq_zero ((TwistedCoboundaries θ).submoduleOf _)).1 (y.symm.trans (DFunLike.congr_fun z _)))))))⟩
    obtain ⟨j, rfl⟩ := z
    obtain rfl : κ = ρ (k ^ j) := funext fun y => Subtype.ext (w y)
    obtain ⟨N, y⟩ := inv_zpow k j ▸ isNilpotent_map_zpow_sub_one K this j
    exact ⟨N, (it _ N ⟨d, u⟩).symm.trans (by rw [y]; rfl)⟩
  · obtain ⟨θ, cθ, kθ⟩ := exists_continuous_character_ker_eq st' cU.1
    have b := fun y (m : y ∈ B.subgroupOf U) => (kθ y).2 (l m)
    obtain ⟨f, g1, g2⟩ := H k θ cθ b
    obtain ⟨A, a⟩ := exists_induced_cohomology_operator g2 g1
    refine (kθ _).1 (by_contra fun o => ?_)
    obtain ⟨v, w⟩ := ((hasEigenvalue_iff_of_det_eq_prod (fun x => h1 k _ θ A x (fun _ => rfl) cθ (fun e => o (by rw [e]; rfl)) b a) _).2 ⟨i, rfl⟩).exists_hasEigenvector
    obtain ⟨N, z⟩ := nl' a (m θ cθ (fun y => (kθ y).2) _ (Subgroup.mem_zpowers _) _ fun _ => rfl)
    have : (A - 1).HasEigenvector (θ (c k i) - 1) v := ⟨End.mem_eigenspace_iff.2 (by simp [w.apply_eq_smul, sub_smul]), w.2⟩
    exact smul_ne_zero (pow_ne_zero N (sub_ne_zero.2 o)) w.2 ((this.pow_apply N).symm.trans (DFunLike.congr_fun z v))
  have ke := C.Ke_of_Cr cU cτ
  let T : U ≃* U := ⟨⟨fun y => ⟨_, (ke.2 y).2 y.2⟩, fun y => ⟨_, (ke.inv.2 y).2 y.2⟩, fun y => Subtype.ext (τ.symm_apply_apply _), fun y => Subtype.ext (τ.apply_symm_apply _)⟩, fun a b => Subtype.ext (map_mul τ a.1 b.1)⟩
  have cT : Continuous T := (cτ.comp continuous_subtype_val).subtype_mk _
  have cT' : Continuous T.symm := ((C.continuous_inv_mulAut_of_t2 cτ).comp continuous_subtype_val).subtype_mk _
  let γ := D.normalizerMonoidHom ⟨τ, nm⟩
  let θ := ψ.comp T.toMonoidHom
  have kθ : ∀ y, θ y = 1 ↔ y.1 ∈ B := fun y => (kψ _).trans (τB y)
  let Z : ContinuousTwistedCocycles ψ ≃ₗ[ℂ_[p]] ContinuousTwistedCocycles θ := (LinearEquiv.funCongrLeft _ _ T.toEquiv).ofSubmodules _ _ (le_antisymm (by rintro _ ⟨d, m, rfl⟩; exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp cT, fun u v => (congrArg d (map_mul T u v)).trans ((mem_Zc_iff_continuous_cocycle.1 m).2 ..)⟩)
    fun d m => ⟨d ∘ T.symm, mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp cT', fun u v => by simpa [θ] using (mem_Zc_iff_continuous_cocycle.1 m).2 (T.symm u) (T.symm v)⟩, funext fun y => congrArg d (T.symm_apply_apply y)⟩)
  let Φ : IR.TwistedFirstCohomology ψ ≃ₗ[ℂ_[p]] IR.TwistedFirstCohomology θ := Submodule.Quotient.equiv _ _ Z (Submodule.ext (Z.surjective.forall.2 fun d => (Submodule.mem_map_equiv _).trans (by
    rw [Z.symm_apply_apply]
    exact Submodule.mem_span_singleton.trans (.trans (exists_congr fun a => T.surjective.right_cancellable.symm) Submodule.mem_span_singleton.symm))))
  choose π hπ using fun k : D => exists_equiv_of_prod_sub_eq fun a => (h1 k (ρ k) θ (Φ.conj (σ (γ k)⁻¹)) a (fun _ => rfl) (cψ.comp cT) (fun e => n1 (MonoidHom.ext (T.surjective.forall.2 (DFunLike.congr_fun e)))) (fun y => (kθ y).2)
    (Z.surjective.forall.2 fun d => (on (γ k)⁻¹ d).elim fun d' w => ⟨Z d', funext fun y => (congrFun w.1 (T y)).trans (congrArg d.1 (Subtype.ext (congrArg (τ <| k.1 ·) (τ.symm_apply_apply _)))),
      congrArg Φ ((congrArg _ (Φ.symm_apply_apply (Submodule.Quotient.mk d))).trans w.2)⟩)).symm.trans (.trans (by
        rw [← LinearMap.det_conj (a • 1 - σ (γ k)⁻¹) Φ]; exact congrArg _ (LinearMap.ext fun v => by simp)) (h1 (γ k) _ ψ _ a (fun _ => rfl) cψ n1 b1 (on (γ k)⁻¹)))
  let μ (φ : U →* ℂ_[p]) (h : ∀ y, φ y = 1 ↔ y.1 ∈ B) (i) : D →* ℂ_[p]ˣ := .mk' (fun k => φ.toHomUnits (c k i)) fun a b => Units.ext (((fa h).2 ((fa kψ).1 (h2 a b i))).symm.trans (map_mul ..))
  let S (e : Equiv.Perm (Fin n)) : Subgroup D := ⨅ i, ((μ ψ kψ (e i)).comp γ.toMonoidHom).eqLocus (μ θ kθ i)
  obtain ⟨e, -, f⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := S) (g := fun _ => 1) (s := Finset.univ) (Set.eq_univ_of_forall fun k => Set.mem_iUnion₂.2 ⟨π k, Finset.mem_univ _, k, Subgroup.mem_iInf.2 fun i => Units.ext (hπ k i), one_mul k⟩)
  have one : ∀ k i, ψ (T (c k i)) = ψ (c (γ k) (e i)) := fun k i => by
    obtain ⟨j, j0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero f.1 k
    have w : ψ (c (γ k) (e i)) ^ j = ψ (T (c k i)) ^ j := congrArg Units.val ((map_pow ..).symm.trans ((Subgroup.mem_iInf.1 m i).trans (map_pow ..)))
    exact (fa kψ).2 (mem_of_pow_mem_of_St st (Subtype.prop _) j0.ne' ((kψ (_ ^ j)).1 (by rw [map_pow, map_mul, mul_pow, w, ← mul_pow, ← map_mul, inv_mul_cancel, map_one, one_pow])))
  have all : ∀ (j : ℕ) i, ((τ ^ j) (c k i))⁻¹ * c ((γ ^ j) k) ((e ^ j) i) ∈ B := fun j i => j.rec (by simp) fun j h => by
    simpa [pow_succ', mul_assoc, T] using mul_mem ((τB _).2 h) ((fa kψ).1 (one ((γ ^ j) k) ((e ^ j) i)))
  intro k' i w
  have := all n.factorial i
  rwa [show e ^ n.factorial = 1 by simpa [Fintype.card_perm] using pow_card_eq_one (x := e), ← map_pow, show D.normalizerMonoidHom (⟨τ, nm⟩ ^ n.factorial) k = k' from Subtype.ext w.symm] at this
end ProPGrothendieck.SO.A.U
