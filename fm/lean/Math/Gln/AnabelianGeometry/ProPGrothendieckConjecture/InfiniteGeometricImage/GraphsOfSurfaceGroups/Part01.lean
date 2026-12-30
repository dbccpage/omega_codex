import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DeepSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
section
open ProPGrothendieck.SO.M ProPGrothendieck.TowerLevels₃ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ MulAction
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
theorem b1_of (lv : M.ExistsDeepLevels₂) (tb : M.TreeOfFamily) (ew : M.EdgeGroupNotDeep) (pj : M.LevelProjectionFormula) (kc : M.OrthogonalLinesFiniteClasses) : B1 := by
  intro p _ M P hP by' hF
  classical
  obtain ⟨-, N0, hN0⟩ := lv p M
  obtain ⟨Nf, hNf⟩ := b0_fr M
  obtain ⟨l0, e0⟩ := hN0 (N0 ⊓ Nf) inf_le_left
  have fr := hNf l0.O.toSubgroup inferInstance (by rw [e0]; exact inf_le_right)
  obtain ⟨W, cW, hW⟩ := U.exists_layer_le_ker_of_exponent_class_two l0.Y
  have om := V.exponentPQuotientStatement_holds p l0.Y W hW
  have nW := C.normal_of_Cr cW
  have ck : ∀ k ∈ P, Continuous k := fun k hk => let ⟨_, _, b⟩ := by' k hk; b.1
  choose L h1 h2 S h3 using hF
  choose y y1 a a1 a2 using fun N => b0_pick tb ew hP l0 fr nW om (L N) (h3 N)
  have D : ∀ (l : SO.M.MarkedLevel M) N, N ≤ l.O → ∀ k ∈ P, ∀ k' ∈ P, ∀ n, OrthogonalOnLevel l ((k (y N).1) ^ n) ((k' (y N).1) ^ n) := fun l N le k hk k' hk' n =>
    b0_down pj hP ((h1 N).trans le) (fun k hk k' hk' m => b0_lev by' (h2 N) (h3 N) (a1 N) (a2 N) hk hk' m) hk hk' n
  have cB : IsClosed {z | ∃ h : z ∈ l0.O.toSubgroup, l0.q ⟨z, h⟩ ∉ W} := by
    have : {z | ∃ h : z ∈ l0.O.toSubgroup, l0.q ⟨z, h⟩ ∉ W}ᶜ = (l0.O.toSubgroup : Set M.Q)ᶜ ∪ Subtype.val '' (l0.q ⁻¹' (W : Set l0.Y.Q)) := Set.ext fun z => ⟨fun h => by
      by_cases m : z ∈ l0.O.toSubgroup
      · exact Or.inr ⟨⟨z, m⟩, by_contra fun w => h ⟨m, w⟩, rfl⟩
      · exact Or.inl m, by
      rintro (h | ⟨z, h, rfl⟩) ⟨m, w⟩
      · exact h m
      · exact w h⟩
    exact isOpen_compl_iff.1 (this ▸ l0.O.isClosed.isOpen_compl.union (l0.O.isOpen.isOpenMap_subtype_val _ (cW.1.preimage l0.con)))
  have : Nonempty (OpenNormalSubgroup M.Q) := ⟨N0⟩
  obtain ⟨y0, hy0⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N : OpenNormalSubgroup M.Q => closure {z | ∃ N' ≤ N, z = (y N').1})
    (fun N N' => ⟨N ⊓ N', closure_mono fun _ ⟨K, le, e⟩ => ⟨K, le.trans inf_le_left, e⟩, closure_mono fun _ ⟨K, le, e⟩ => ⟨K, le.trans inf_le_right, e⟩⟩)
    (fun N => ⟨_, subset_closure ⟨N, le_rfl, rfl⟩⟩) (fun _ => isClosed_closure.isCompact) fun _ => isClosed_closure
  have icl : ∀ (C : Set M.Q) N, IsClosed C → (∀ N' ≤ N, (y N').1 ∈ C) → y0 ∈ C := fun C N cC h =>
    closure_minimal (by rintro _ ⟨N', le, rfl⟩; exact h N' le) cC (Set.mem_iInter.1 hy0 N)
  obtain ⟨m0, w0⟩ := icl _ N0 cB fun N' _ => ⟨(y N').2, y1 N'⟩
  have yO : ∀ l : SO.M.MarkedLevel M, ∀ k ∈ P, ∀ k' ∈ P, ∀ n, OrthogonalOnLevel l ((k y0) ^ n) ((k' y0) ^ n) := fun l k hk k' hk' n =>
    icl {z | OrthogonalOnLevel l ((k z) ^ n) ((k' z) ^ n)} l.O (b0_cl l ((ck k hk).pow n) ((ck k' hk').pow n)) fun N' le => D l N' le k hk k' hk' n
  have nc : y0 ∉ Cusp M.x := fun h => w0 (by rw [b0_ker l0 h m0]; exact W.one_mem)
  have y01 : y0 ≠ 1 := fun e => nc ⟨M.o, 1, by rw [e]; exact one_mem _⟩
  obtain ⟨yy, my, dy, uy⟩ := b0_root M y01
  obtain ⟨T0, hT0⟩ := kc p M {z | ∃ k ∈ P, z = k y0} (by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ l g n
    have := yO l k hk (MulAut.conj g * k') (mul_mem (hP ⟨g, rfl⟩) hk') n
    simpa [conj_pow] using this)
  choose! ρ r1 r2 r3 using fun (d : M.Q) (h : d ≠ 1) => b0_root M h
  suffices H : ∀ k ∈ P, ∃ t ∈ T0.image ρ, ConjCyc t (k yy) by
    refine ⟨yy, ⟨my, fun ⟨c, t, h⟩ => nc ⟨c, t, b0_min h dy⟩, y0, dy, y01, fun l g n => by simpa [conj_pow] using yO l 1 (one_mem _) (MulAut.conj g) (hP ⟨g, rfl⟩) n⟩, fun k hk => ?_⟩
    choose t t1 t2 using fun j : ℕ => H _ (pow_mem hk j)
    obtain ⟨i, j, lt, e⟩ := (T0.image ρ).finite_toSet.exists_lt_map_eq_of_forall_mem t1
    obtain ⟨g, o⟩ := conjCyc_trans (conjCyc_symm₂ (t2 i)) (e ▸ t2 j)
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have c := ck _ (inv_mem (pow_mem hk i))
    refine ⟨N + 1, N.succ_ne_zero, (k ^ i)⁻¹ g, le_antisymm ?_ ?_⟩
    · simpa [add_assoc, pow_add k i] using b0_le (k ^ i)⁻¹.toMonoidHom c o.le
    · simpa [add_assoc, pow_add k i] using b0_le (k ^ i)⁻¹.toMonoidHom c o.ge
  intro k hk
  obtain ⟨t, tT, q, hq⟩ := hT0 _ ⟨k, hk, rfl⟩
  have t1 : t ≠ 1 := fun e => y01 (by
    have := b0_one (e ▸ hq)
    rw [conj_eq_one_iff] at this
    exact (map_eq_one_iff k k.injective).1 this)
  have cj : ∀ g : M.Q, Continuous (MulAut.conj g).toMonoidHom := fun g => show Continuous fun z => g * z * g⁻¹ by fun_prop
  refine ⟨ρ t, Finset.mem_image_of_mem _ tT, q⁻¹, ?_⟩
  have A : k y0 ∈ Cyc (q⁻¹ * ρ t * q⁻¹⁻¹) := by
    have := b0_map _ (cj q⁻¹) (b0_min (r2 t t1) hq)
    simpa [mul_assoc] using this
  have le1 : Cyc (q⁻¹ * ρ t * q⁻¹⁻¹) ≤ Cyc (k yy) := by
    have h0 : y0 ∈ Cyc (k⁻¹ (q⁻¹ * ρ t * q⁻¹⁻¹)) := by
      have := b0_map k⁻¹.toMonoidHom (ck _ (inv_mem hk)) A
      simpa using this
    have := b0_le k.toMonoidHom (ck k hk) (uy _ h0)
    simpa using this
  have le2 : Cyc (k yy) ≤ Cyc (q⁻¹ * ρ t * q⁻¹⁻¹) := by
    have h1 : Cyc (ρ t) ≤ Cyc (q * k yy * q⁻¹) := by
      have := b0_le _ (cj q) le1
      simpa [mul_assoc] using this
    have := b0_le _ (cj q⁻¹) ((r1 t t1).2 _ h1)
    simpa [mul_assoc] using this
  exact le_antisymm le2 le1
end
open ProPGrothendieck.SO.M ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem finiteOrbitFamilyNormalizer_of_hypotheses (pa : IntersectionNumbers) (fx : NodeGivesOrthogonalClass) : FiniteOrbitFamilyNormalizer := by
  intro p _ Y E _ _ _ _ α V cα iG inf hm' x x1 fo
  rw [MonoidHom.range_eq_map] at iG inf ⊢
  have cΓ : IsClosed ((⊤ : Subgroup E) : Set E) := isClosed_univ
  have hm : ∀ e ∈ (⊤ : Subgroup E), HasMultiplier₂ (α e) 1 := fun e _ => hm' e
  generalize (⊤ : Subgroup E) = Γ at *
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  have cP : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 cΓ.isCompact
  obtain ⟨a, na, oa⟩ := fx p Y (Γ.map α) ⟨iG, Γ, _, _, inferInstance, inferInstance, α.comp Γ.subtype, cα.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), by rw [MonoidHom.range_comp, Subgroup.range_subtype]⟩ inf (by
    rintro _ ⟨e, m, rfl⟩ u w
    obtain ⟨O, cr, le⟩ := exists_Cr_subset_of_isOpen Y isOpen_univ trivial
    obtain ⟨g, y, L, s, b⟩ := exists_surface_generators_dual_basis Y cr.1
    have i : Fin g := ⟨0, zero_lt_two.trans_le s.1⟩
    obtain ⟨t, -, f⟩ := ((h O cr.1).1 _).1 (b.1 (.inl i)).1
    have := ((h O cr.1).2.2.1 _ u w (Ke_of_Cr cr w.1) t (y (.inl i))).symm.trans ((h O cr.1).2.2.1 _ 1 (hm e m) (Ke_of_Cr cr w.1) _ _)
    rw [Units.ext (mul_right_cancel₀ (by rw [f]; simp [show L (.inl i) (y (.inl i)) = _ from (b.1 (.inl i)).2.2 (.inl i)]) this)]
    exact .one) ⟨_, x1, fun O i cr m => by
    have := normal_of_Cr cr
    obtain ⟨W, w⟩ := mk_op cα _ cr.1 (fun e => cr.2 _ (cP e)) (Filter.mem_of_superset (V.isOpen.mem_nhds V.one_mem) fo)
    have := Subgroup.finiteIndex_of_finite_quotient (H := W.toSubgroup)
    refine ⟨(W.toSubgroup ⊓ Γ).map α, Subgroup.map_mono inf_le_right, fun z => ?_, ?_⟩
    · rw [← Subgroup.relIndex_comap] at z
      exact Subgroup.FiniteIndex.index_ne_zero ((Subgroup.inf_relIndex_right _ _).symm.trans (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map α _) z))
    rintro _ ⟨e, m', rfl⟩
    obtain ⟨q, a, b⟩ := w e m'.1
    refine ⟨(Ke_of_Cr cr (cP e)).2, fun l l' u v => ?_⟩
    replace b := pow_mem_cyc_pow (mem_cyc_conj_iff₅.1 b) i
    rw [← inv_inv q, inv_inv q⁻¹, conj_pow, ← map_pow] at b
    rw [← congrFun (form_comp_conj u (inv_mem a)) (α e _), ← congrFun (form_comp_conj v (inv_mem a)) (α e _)]
    obtain ⟨f, hf⟩ := exists_monoidHom_eq_form u
    obtain ⟨f', hf'⟩ := exists_monoidHom_eq_form v
    exact closure_minimal (t := {z | l (x ^ i) * l' z = l z * l' (x ^ i)}) (by
      rintro _ ⟨k, rfl⟩
      show l (x ^ i) * l' ((x ^ i) ^ k) = l ((x ^ i) ^ k) * l' (x ^ i)
      rw [show l' ((x ^ i) ^ k) = _ from hf' (⟨_, m⟩ ^ k), show l ((x ^ i) ^ k) = _ from hf (⟨_, m⟩ ^ k), map_zpow f, map_zpow f', toAdd_zpow, toAdd_zpow, ← hf, ← hf', mul_smul_comm, smul_mul_assoc]) (isClosed_eq (continuous_const.mul v.1) (u.1.mul continuous_const)) b⟩
  refine ⟨{a | HoldsForPowersOnAllLayers p (Γ.map α) a ∧ ∀ b, HoldsForPowersOnAllLayers p (Γ.map α) b → Og a b}, ⟨a, na, oa⟩, fun z => z.1.1 rfl, fun a u b v => u.2 b v.1, fun e nm ce a u => ⟨nd_apply_of_continuous nm ce u.1, fun b v O cr g i => ?_⟩⟩
  obtain ⟨q, w⟩ := exists_hasMultiplier_of_continuous h ce
  simpa [pairing_zero_iff h cr.1] using ((h O cr.1).2.2.1 _ q w (Ke_of_Cr cr w.1) _ _).trans (mul_eq_zero_of_right _ ((pairing_zero_iff h cr.1).1 (u.2 _ (nd_apply_of_continuous (inv_mem nm) (continuous_inv_mulAut_of_t2 ce) v) O cr (e⁻¹ g) i)))
end ProPGrothendieck.SO.SurfaceGraphMultiplier
