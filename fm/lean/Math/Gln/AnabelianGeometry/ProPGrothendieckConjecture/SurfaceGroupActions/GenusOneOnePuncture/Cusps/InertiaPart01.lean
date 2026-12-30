import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Cusps.CuspLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.TwoCuspCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureMarking X)
theorem exists_nontrivial_unramified_character : ∃ θ : X.Q →* ℂ_[p], IsOpen (θ.ker : Set X.Q) ∧ Kx M.x ≤ θ.ker ∧ ∃ v, θ v ≠ 1 := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  obtain ⟨t, ⟨a, b⟩, -⟩ := X.fr (rootsOfUnity p ℂ_[p]) (fun g => ⟨1, Subtype.ext (by simpa using (mem_rootsOfUnity _ _).1 g.2)⟩) fun _ => h.toRootsOfUnity
  replace b : ∀ j, t (X.z j) = _ := congrFun b
  have o := (a.comp fun s => (s.1 : ℂ_[p])).isOpen_fiber 1
  refine ⟨(Units.coeHom _).comp ((Subgroup.subtype _).comp t), o, loop_normalClosure_le M _ (Subgroup.isClosed_of_isOpen _ o) ?_, M.z (.inl 0), by simpa [b] using h.ne_one (Fact.out : p.Prime).one_lt⟩
  have : t M.x = 1 := by simp [M.lop.1, rel, b]
  simp [this]
theorem eq_zero_of_conj_equivariant_of_loop_eq_zero {N : Subgroup X.Q} [n : N.Normal] (o : IsOpen (N : Set X.Q)) (m : M.x ∈ N) {f : X.F} (h : IsZeroExtendedHom N f) {θ : X.Q → ℂ_[p]} (i : ∀ v a, f (v * a * v⁻¹) = θ v * f a) {v} (t : θ v ≠ 1)
    (e : f M.x = 0) : f = 0 := hom_eq_zero_of_eq_zero_on_open o h fun y k => by
  have h1 : f 1 = 0 := by simpa using h.2.2 1 N.one_mem 1 N.one_mem
  let D : Subgroup X.Q := ⟨⟨⟨{y | y ∈ N ∧ f y = 0}, fun x y => ⟨N.mul_mem x.1 y.1, by rw [h.2.2 _ x.1 _ y.1, x.2, y.2, add_zero]⟩⟩, N.one_mem, h1⟩,
    fun x => ⟨N.inv_mem x.1, by simpa [h1, x.2] using (h.2.2 _ x.1 _ (N.inv_mem x.1)).symm⟩⟩
  have : D.Normal := ⟨fun x a g => ⟨n.conj_mem _ a.1 g, by rw [i, a.2, mul_zero]⟩⟩
  obtain ⟨a, b⟩ := commutator_mem_of_loop_mem_closed_normal M D ((N.isClosed_of_isOpen o).inter (isClosed_eq h.1 continuous_const)) ⟨m, e⟩ v y
  have := h.2.2 _ a _ k
  rw [b, inv_mul_cancel_right, i, zero_add] at this
  exact by_contra fun u => t (mul_right_cancel₀ u (this.trans (one_mul _).symm))
theorem le_I0 : I0 := by
  intro p _ X M H s Θ Θ' pt rg pt' uu T0 V o0 oV kV f ho ne z ev
  by_contra nz
  obtain ⟨T, oT, hT, -⟩ := unipotent_op_holds p X 1 Θ pt.2.2.2.1
  have pf : IsKilledByIteratedDifferences V 2 f := ⟨ho.1, iteratedDifference_two_eq_zero_of_hom ho⟩
  replace ev : T f = z • f := by
    obtain ⟨d, ρ, φ, t, -, h, -⟩ := ((unipotent_an_holds p X).2 V 2 oV).2.2
    obtain ⟨x, rfl⟩ := h f pf
    rw [← ev, o0 _ ρ φ t, oT _ ρ φ t]
  obtain ⟨θ, oK, kK, v₀, t₀⟩ := exists_nontrivial_unramified_character M
  obtain ⟨fu, fk, -, -, tp⟩ := M.auxiliaryFullCondition
  have cf := M.con.2.1
  obtain ⟨N₂, l₂, o₂, -, s₂, -⟩ := unipotent_dc_holds p M.B ((V ⊓ θ.ker).comap M.f.symm.toMonoidHom) ((oV.inter oK).preimage (cf.continuous_symm_of_equiv_compact_to_t2 (f := M.f.toEquiv)))
  have mN := fun q => mem_stableCore (X := M.B) (O := (V ⊓ θ.ker).comap M.f.symm.toMonoidHom) (q := q)
  generalize stableCore M.B _ = N' at mN
  have oN : IsOpen (N' : Set M.B.Q) := Subgroup.isOpen_mono (fun q u => (mN q).2 fun e => l₂ (s₂ e q u)) o₂
  obtain ⟨d, ρ', φ', t', m'⟩ := unipotent_ha_holds.1 p M.B N' ⟨oN, fun e q u => (mN _).2 fun e' => by simpa using (mN q).1 u (e' * e)⟩
  obtain ⟨-, inj, su, w⟩ := unipotent_ha_holds.2 p M.B _ ρ' φ' N' t' m'
  obtain ⟨nN, -, r1, cm⟩ := w _ fu
  let N := N'.comap M.f.toMonoidHom
  have oN' : IsOpen (N : Set X.Q) := oN.preimage cf
  have lN : N ≤ V ⊓ θ.ker := fun q u => by simpa using (mN _).1 u 1
  have xN (r : ℤ_[p]) : M.u (.ofAdd r) ∈ N := (mN _).2 fun e => by
    have := M.B.inn.1
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (tp ▸ Subgroup.mem_top e)
    obtain ⟨y, rfl⟩ := (fu.2.1.comp M.f.surjective) y
    rw [map_mul, MulAut.mul_apply, Function.comp, (fu.2.2 1 _).2, Subgroup.mem_comap]
    simp only [MulAut.conj_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv, ← fk, MulEquiv.symm_apply_apply, M.lop.2]
    exact le_inf kV kK (conj_loop_line_mem_normalClosure M _ _)
  have tf : TransformsBy₂ (ρ'.comp M.φ) fun i => φ' i ∘ M.f := ⟨t'.1.comp M.con.2.2, fun i => ⟨(t'.2 i).1.comp cf, fun e q => (congrArg (φ' i) (by rw [fk, map_inv])).trans ((t'.2 i).2 (M.φ e) (M.f q))⟩⟩
  obtain ⟨Θ₀, -, se⟩ := se_holds₂ p H X.odd pt.1
  have oT' : ∀ c, T (cb φ' c ∘ M.f) = cb φ' (Θ' _ ρ' *ᵥ c) ∘ M.f := fun c => by
    have := (se _ ((ρ'.comp M.φ).comp s) (tf.1.comp pt.2.1)).1
    rw [(this _).1 (pt'.2.2.2.2 _ _ t'.1), ← (this _).1 (pt.2.2.2.2 _ _ tf.1)]
    exact oT _ _ _ tf c
  have inj' : ∀ c c', cb φ' c ∘ M.f = cb φ' c' ∘ M.f → c = c' := fun c c' e => inj (M.f.surjective.injective_comp_right e)
  have sm : ∀ (a : ℂ_[p]) c, cb φ' (a • c) = a • cb φ' c := (functionCombinationMap φ').map_smul
  have := N.quotient_finite_of_isOpen oN'
  have key := eigenvector_eq_zero_of_trace_eq_zero N (((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp (ρ'.comp (M.B.j.comp M.i))).comp M.f.toMonoidHom) (Θ := Θ' _ ρ') (z := z)
    (fun e => nz ⟨0, by simpa using e⟩) (fun v u => (congrArg bc (r1 _ u)).trans bc_one₂) (fun v => cm 1 Θ' pt'.2.2.2.1 _) (F := θ)
    (Submodule.subset_span ⟨θ, rfl, fun v u => (lN u).2, fun c u e => inj' _ _ ?_⟩) (fun v u => (lN u).2) fun v n => .inr (uu _ ρ' φ' N' t' m' _ ?_)
  · have l : N ≤ V := fun q u => (lN u).1
    have mm : ∀ y, M.f.symm y ∈ N ↔ y ∈ N' := fun y => by simp [N]
    obtain ⟨c', e⟩ := (su ((subgroupCharFunction N * f) ∘ M.f.symm)).2 ⟨((isLocallyConstant_subgroupCharFunction₂ oN').continuous.mul ho.1).comp (cf.continuous_symm_of_equiv_compact_to_t2 (f := M.f.toEquiv)),
      fun x u => by simp [subgroupCharFunction, mm, u], fun x u y v => by simp [subgroupCharFunction, mm, u, v, N.mul_mem, ho.2.2 _ (l ((mm x).2 u)) _ (l ((mm y).2 v))]⟩
    replace e : cb φ' c' ∘ M.f = subgroupCharFunction N * f := by rw [← e]; ext; simp
    obtain ⟨-, a, b⟩ := hT N 2 (subgroupCharFunction N) f oN' (degreeBelow_subgroupCharFunction₂ oN' 1) (unipotent_mono pf l le_rfl)
    rw [key c' (inj' _ _ (by rw [← oT', sm, Pi.smul_comp, e, a, b (isLocallyConstant_subgroupCharFunction₂ oN'), ev]; simp))] at e
    exact ne (hom_eq_zero_of_eq_zero_on_open oN' ho fun y u => by simpa [subgroupCharFunction, u, cb] using (congrFun e y).symm)
  · have ho := (su _).1 ⟨c, rfl⟩
    replace ho : IsZeroExtendedHom N (cb φ' c ∘ M.f) := ⟨ho.1.comp cf, fun x n => ho.2.1 _ n, fun x u y v => by simpa using ho.2.2 _ u _ v⟩
    refine (eq_zero_of_conj_equivariant_of_loop_eq_zero M oN' (xN 1) ho (θ := θ) (fun v y => ?_) t₀ (by_contra fun n => nz ⟨-1, ?_⟩)).trans (by ext; simp [cb])
    · conv_lhs => rw [← u v, sm]
      refine congrArg (θ v * ·) ((combination_rep_mulVec_apply t' _ _ _).trans ?_)
      simp only [MonoidHom.comp_apply]
      rw [← map_inv, ← map_inv, (fu.2.2 1 _).2]
      simp [mul_assoc]
    · have := apply_cusp_line_eq_neg_weight_mul_of_hom M unipotent_an_holds pt.2.2.2.1 oT oN' ho 1 1 (by simpa using xN 1)
      rw [oT', e, sm, one_mul, inv_one, mul_one] at this
      simpa using mul_right_cancel₀ n this
  rintro y _ ⟨a, rfl⟩ u
  exact n (by simpa [mul_assoc, N] using nN.conj_mem _ (N'.mul_mem (xN a.toAdd) u) y⁻¹)
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
