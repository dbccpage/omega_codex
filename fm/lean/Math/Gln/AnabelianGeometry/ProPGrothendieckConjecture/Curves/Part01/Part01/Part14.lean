import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime]
section
variable {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
omit [Fact p.Prime] in
theorem isFreeProPOn_comp_equiv (φ : A ≃* B) (c : Continuous φ) (c' : Continuous φ.symm) {n : ℕ} {y : Fin (n + 2) → A} (f : CurveTowers.A.IsFreeProPOn₂ p y) : CurveTowers.A.IsFreeProPOn₂ p (φ ∘ y) := by
  refine ⟨fun U => (f.1 (U.comap φ.toMonoidHom c)).imp fun e o => (Subgroup.index_comap_of_surjective _ φ.surjective).symm.trans o, fun D _ _ d α => ?_⟩
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := f.2 D d α
  refine ⟨t.comp φ.symm.toMonoidHom, ⟨t1.comp_continuous c', funext fun i => (congrArg t (φ.symm_apply_apply _)).trans (congrFun t2 i)⟩, fun s ⟨s1, s2⟩ => ?_⟩
  rw [← t3 (s.comp φ.toMonoidHom) ⟨s1.comp_continuous c, s2⟩]
  exact MonoidHom.ext fun z => congrArg s (φ.apply_symm_apply z).symm
theorem Bl_of_continuous_mulEquiv (φ : A ≃* B) (c : Continuous φ) (c' : Continuous φ.symm) {R : (B →* ℂ_[p]) → Prop} {R' : (A →* ℂ_[p]) → Prop} (i : ∀ ψ, R ψ → R' (ψ.comp φ.toMonoidHom)) (b : ContainsCharacterBall p R) : ContainsCharacterBall p R' := by
  obtain ⟨l, k, l1, l2⟩ := b
  refine ⟨l.comp φ.toMonoidHom, k, l1.comp c, fun m m1 m2 => (l2 (m.comp φ.symm.toMonoidHom) (m1.comp c') fun y => by simpa using m2 (φ.symm y)).mono fun _ ⟨θ, ψ, a, b, d⟩ => ⟨θ, _, a, fun y => ?_, i ψ d⟩⟩
  simpa using b (φ y)
theorem free_eq_one_of_pow_prime_pow_eq_one [Pf A] {n a : ℕ} {z : Fin (n + 2) → A} (f : CurveTowers.A.IsFreeProPOn₂ p z) {y : A} (h : y ^ p ^ a = 1) : y = 1 := by_contra fun o => by
  have rl : ∀ {D : Type} [Group D] (a b : Fin 0 → D) (c : Fin (n + 3) → D), CuspidalExtension.rel a b c = (List.ofFn fun i : Fin (n + 2) => c i.castSucc).prod * c (Fin.last _) := fun a b c => by
    rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ', List.prod_concat]
  choose c hc using fun i => ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 A f.1 (Fin.snoc (α := fun _ => A) z (List.ofFn z).prod⁻¹ i)).exists
  obtain ⟨x, x1, x2, -⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p 0 (n + 3) A ⟨Fin.elim0, Fin.elim0, c, f.1, by simp only [rl, hc, Fin.snoc_castSucc, Fin.snoc_last, mul_inv_cancel], fun D _ _ d u v w r =>
    (existsUnique_congr fun t => and_congr_right' ⟨fun e => ⟨(·.elim0), (·.elim0), Fin.lastCases (by
      rw [hc, Fin.snoc_last, map_inv, map_list_prod, List.map_ofFn, e]
      exact inv_eq_of_mul_eq_one_right ((rl u v w).symm.trans r)) fun i => by rw [hc, Fin.snoc_castSucc]; exact congrFun e i⟩,
      fun e => funext fun i => by simpa only [hc, Fin.snoc_castSucc, Function.comp] using e.2.2 i.castSucc⟩).1 (f.2 D d fun i => w i.castSucc)⟩ y (by omega) o
  obtain ⟨t, rfl⟩ := (x2 y).1 (.refl _)
  have := congrArg toAdd (x1 ((map_pow x t _).trans (h.trans (map_one x).symm)))
  rw [toAdd_pow, toAdd_one, smul_eq_zero_iff_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), toAdd_eq_zero] at this
  exact o (by rw [this, map_one])
end
variable {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {Y : Su p} {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Y.Q} {T : BranchedGaloisCover (Qb p) Y.Q} {ε : T.KK →ₐ[Qb p] Ω}
  (G : HyperbolicCurves.IsProPCurveGroup p C h) (t : brT h T ε)
include G t
theorem Kv_iff_mem_Iv {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants (Qb p) V) {W} (w : ∀ a, ε a ∈ V ↔ a ∈ W) (d : Y.Q) : Kv (T.af d) W ↔ d ∈ AbsoluteGenusZero.InertiaImage h V := by
  have := G.1.2.2.2.1
  rw [mem_Iv_iff_exists_stabilizer G.1 v]
  refine ⟨fun o => ?_, fun ⟨s, a, b⟩ z => by rw [← b, ← w, ← w, t.1, a]⟩
  obtain ⟨s, rfl⟩ := G.2.2.1 d
  obtain ⟨U, u, e⟩ := exists_place_apply_mem_iff v s⁻¹
  replace e : ∀ z, z ∈ U ↔ s.1 z ∈ V := fun z => by rw [← e]; exact iff_of_eq (congrArg (· ∈ U) (s.1.symm_apply_apply z).symm)
  obtain ⟨r, r1, r2⟩ := ((place_comap_and_exists_conj h.ker (isClosed_eq G.2.1 continuous_const) ε t.2).2 V v).2 U u fun a => by rw [e, ← t.1, w, w, o]
  exact ⟨s * r, fun z => (e _).symm.trans (r2 z), by rw [map_mul, show h r = 1 from r1, mul_one]⟩
theorem map_fixedField_top_eq : (fx (Qb p) T.af ⊤).map ε = M := by
  have := G.1.2.2.2.1
  refine le_antisymm ?_ fun z m => ?_
  · rintro _ ⟨w, m, rfl⟩
    obtain ⟨y, e⟩ := (forall_top_fixed_iff_mem_range_val (M := M) (ε w)).1 fun s _ => (t.1 s w).symm.trans (congrArg ε ((tower_mem_fixedField_top_iff T w).1 m _))
    exact (show ε w ∈ M from e ▸ y.2)
  · obtain ⟨w, rfl⟩ := (t.2 z).1 fun s _ => s.1.commutes ⟨z, m⟩
    exact ⟨w, (tower_mem_fixedField_top_iff T w).2 (G.2.2.1.forall.2 fun s => ε.injective ((t.1 s w).trans (s.1.commutes ⟨_, m⟩))), rfl⟩
theorem exists_frame_in_tower {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {V} (m : brM h S V) (g1 : Y.g = 1) (gn : ProPGrothendieck.IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1) (od : HasGoodOrdinaryReductionOneCusp h) : ∃ (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : _),
    IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) ∧ x ∈ fx (Qb p) T.af ⊤ ∧ D x = 1 ∧ IsGoodOrdinaryGenusOne T v D x S := by
  have := G.1.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  have : Pf Y.Q := {}
  obtain ⟨v', D', x, na, vc, xm, dx, gd, or, sz⟩ := od
  obtain ⟨D, hD⟩ := exists_derivation_restrict_of_stable ε D' fun a => (t.2 _).1 fun s o => by rw [← derivation_comm_algEquiv D' (fun a m => (gd.1.2.2.2.2 a m).1), (t.2 _).2 ⟨a, rfl⟩ s o]
  have e := map_fixedField_top_eq G t
  obtain ⟨x, xm', rfl⟩ := e.ge xm
  obtain ⟨o1, o2⟩ := place_comap_and_exists_conj h.ker (isClosed_eq G.2.1 continuous_const) ε t.2
  have hv : ∀ a, v' (ε a) = v'.comp ε.toRingHom.injective a := fun _ => rfl
  generalize v'.comp ε.toRingHom.injective = v at hv
  have vc' : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖ := fun c => by rw [← hv, ε.commutes, vc]
  have ne : ∀ i, AbsoluteGenusZero.InertiaImage h (V i) ≠ {1} := fun i o => one_ne_zero (α := ℤ_[p]) (((CuspidalExtension.unitriangular_CU_holds p 1 _ Y.Q S (by omega)).2.2 i).1 (a₁ := ofAdd 1) (a₂ := 1)
    ((((m.1 i).2.1.symm.trans o).le ⟨_, rfl⟩).trans (map_one _).symm))
  refine ⟨v, D, x, fun a b => by rw [← hv, ← hv, ← hv, map_add]; exact na _ _, vc', xm', ε.injective ((hD x).trans (dx.trans (map_one ε).symm)), g1, gn, Gd_of_Gd_map hv hD na (e.symm ▸ gd),
    Or_of_Or_map hv hD vc' (e.symm ▸ or), fun i => (V i).comap ε.toRingHom, fun i => ⟨(o2 _ (m.1 i).1).1, fun d => by rw [Kv_iff_mem_Iv G t (m.1 i).1 fun _ => .rfl, (m.1 i).2.1], fun k W w a b => ?_⟩, fun W d w d1 o => ?_⟩
  · obtain ⟨W', w', l⟩ := exists_Pt_extension hv na w
    have a := Sz_map₂ l (fun _ => .rfl) (m.1 i).1 a
    have b := Sz_map₂ l (fun _ => .rfl) (m.1 k).1 b
    rw [e] at a b
    exact (m.1 i).2.2 k (sz W' _ _ w' a b (ne i) (ne k))
  · obtain ⟨U, u, l⟩ := o1 W w
    obtain k | ⟨i, s, k⟩ := m.2 U u
    · exact (d1 (k.le ((Kv_iff_mem_Iv G t u l d).1 o))).elim
    · exact ⟨i, h s, fun a => by rw [← l, t.1, k]; rfl⟩
theorem exists_Md_containing (Z : Finset Ω) (hZ : ∀ z ∈ Z, z ∈ M) (ka : ∀ (γ : RingAut Ω) (g : RingAut (Qb p)), (∀ z ∈ Z, γ z = z) → (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∃ α : MulAut Y.Q, CurveTowers.ActsByRelation h γ (α · = ·)) :
    ∃ N, IsModelSubfield T N ∧ ∀ z ∈ Z, ∃ w ∈ N, ε w = z := by
  classical
  have := G.1.2.2.2.1
  have e := map_fixedField_top_eq G t
  obtain ⟨S, hS⟩ := G.1.1
  let B := (Z ∪ S).preimage ε ε.injective.injOn
  obtain ⟨N, hN⟩ : ∃ N, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) T.KK (algebraMap _ _ c)) := ⟨_, rfl⟩
  have zm : ∀ z ∈ Z ∪ S, z ∈ M := fun z m => (Finset.mem_union.1 m).elim (hZ z) fun o => hS.le (subset_adjoin _ _ o)
  have n1 : ∀ z ∈ Z ∪ S, ∃ w ∈ N, ε w = z := fun z m => by
    obtain ⟨w, -, rfl⟩ := e.ge (zm z m)
    exact ⟨w, hN.ge (Subfield.subset_closure (.inl (Finset.mem_preimage.2 m))), rfl⟩
  have n2 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  refine ⟨N, ⟨⟨B, hN⟩, le_antisymm (adjoin_le_iff.2 (hN.trans_le ((Subfield.closure_le (t := (fx (Qb p) T.af ⊤).toSubfield)).2 ?_))) fun z m => (apply_mem_map_intermediateField_iff₂ (ε := ε)).1 ?_, ?_⟩,
    fun z m => n1 z (Finset.mem_union_left _ m)⟩
  · rintro z (m | ⟨c, rfl⟩)
    · exact apply_mem_map_intermediateField_iff₂.1 (e.ge (zm _ (Finset.mem_preimage.1 m)))
    · exact IntermediateField.algebraMap_mem _ _
  · refine (hS.ge.trans (adjoin_le_iff.2 fun y o => ?_)) (e.le (apply_mem_map_intermediateField_iff₂.2 m))
    obtain ⟨w, a, rfl⟩ := n1 y (Finset.mem_union_right _ o)
    exact apply_mem_map_intermediateField_iff₂.2 (subset_adjoin _ _ a)
  let _ : Algebra T.KK Ω := ε.toRingHom.toAlgebra
  have le : M ≤ (algebraicClosure N Ω).toSubfield.toIntermediateField fun c => mem_algebraicClosure_iff.2 ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).map_of_comp_eq
      (((algebraMap (Qb p) T.KK).comp (algebraMap ℚ_[p] _)).codRestrict N n2) (algebraMap (Qb p) Ω) (RingHom.ext fun c => ε.commutes _)).isAlgebraic := hS.ge.trans (adjoin_le_iff.2 fun y o => by
    obtain ⟨w, a, rfl⟩ := n1 y (Finset.mem_union_right _ o)
    exact (algebraicClosure N Ω).algebraMap_mem ⟨w, a⟩)
  have := isAlgebraic_intermediateField_of_algebraMap_mem (A := M) (algebraicClosure N Ω) fun a => le a.2
  have : IsAlgClosure N Ω := ⟨inferInstance, .trans N (algebraicClosure N Ω) Ω⟩
  have : Normal N (IsScalarTower.toAlgHom N T.KK Ω).fieldRange := normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨z, m, rfl⟩
    obtain ⟨g, hg⟩ := CurveTowers.M.ci_cst σ.symm.toRingEquiv fun c => ε.commutes _ ▸ σ.symm.commutes ⟨_, n2 c⟩
    obtain ⟨α, a⟩ := ka σ.symm.toRingEquiv g (fun z m => let ⟨w, a, b⟩ := n1 z (Finset.mem_union_left _ m); b ▸ σ.symm.commutes ⟨w, a⟩) hg
    refine (t.2 (σ z)).1 fun u o => ?_
    obtain ⟨v, b, c⟩ := a u
    have := b (σ z)
    rw [show σ.symm.toRingEquiv (σ z) = z from σ.symm_apply_apply z, (t.2 z).2 m v (c.symm.trans (by rw [show h u = 1 from o, map_one]))] at this
    exact (σ.eq_symm_apply.1 this).symm
  exact .of_algEquiv (h := this) (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom N T.KK Ω)).symm
end ProPGrothendieck.CurveTowers.A.P
