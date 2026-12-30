import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.TwistedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.Cycles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.ConjugationDegree

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.UniformWeightSurfaceGroups MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}
  {L : SurfaceTowerFloor p ρ W}

theorem ac_cl_eq {k k' : L.P} : cl L k = cl L k' ↔ ∃ c : padicIntMvPowerSeries p L.h, k = k' + c • L.rel := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_span_singleton]
  exact exists_congr fun c => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩

theorem floor_chain_iff_class_eq (hy : FloorHypotheses L) {κ : W → L.P} (hκ : ∀ y, L.IsCrossedHomChain y (κ y)) (y : W) (k : L.P) :
    L.IsCrossedHomChain y k ↔ cl L k = cl L (κ y) := by
  rw [ac_cl_eq]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := ac_uniq hy h (hκ y)
    exact ⟨c, by rw [← hc]; abel⟩
  · rintro ⟨c, rfl⟩
    exact floor_chain_add_smul_relation hy (hκ y) c

theorem exists_boundary_on_chain_classes (L : SurfaceTowerFloor p ρ W) : ∃ dT : TT L →ₗ[padicIntMvPowerSeries p L.h] padicIntMvPowerSeries p L.h, ∀ z : L.P, dT (cl L z) = L.d z := by
  let d : L.P →ₗ[padicIntMvPowerSeries p L.h] padicIntMvPowerSeries p L.h :=
    ⟨⟨L.d, fun a b => dotProduct_add _ a b⟩, fun c a => dotProduct_smul c _ a⟩
  exact ⟨Submodule.liftQ _ d (by
    rw [Submodule.span_singleton_le_iff_mem]; exact ac_d_rel L), fun z => rfl⟩

theorem exists_semilinear_map_on_chain_classes (hy : FloorHypotheses L) {κ : W → L.P} (hκ : ∀ y, L.IsCrossedHomChain y (κ y)) {e : MulAut W} (he : Continuous e)
    {t : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h} (ht : Continuous t.symm) (hψ : ∀ y : W, t (L.ψ y) = L.ψ (e y)) :
    ∃ τ : TT L →+ TT L, (∀ k, τ (cl L k) = cl L (ac_T κ e t k)) ∧ (∀ a x, τ (a • x) = t a • τ x) ∧
      ∀ y, τ (cl L (κ y)) = cl L (κ (e y)) := by
  have h0 : ac_T κ e t L.rel ∈ Submodule.span (padicIntMvPowerSeries p L.h) {L.rel} := by
    have h1 := ac_tw hκ he ht hψ (floor_chain_add_smul_relation hy floor_chain_one 1)
    rw [map_one, zero_add, one_smul] at h1
    obtain ⟨c, hc⟩ := ac_uniq hy h1 floor_chain_one
    exact Submodule.mem_span_singleton.2 ⟨c, by rw [← hc, sub_zero]⟩
  let f := Submodule.mapQ (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel}) (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel})
    (ac_T κ e t) (by rw [Submodule.span_singleton_le_iff_mem]; exact h0)
  exact ⟨f.toAddMonoidHom, fun k => rfl, fun a x => f.map_smulₛₗ a x,
    fun y => (floor_chain_iff_class_eq hy hκ _ _).1 (ac_tw hκ he ht hψ (hκ y))⟩

variable (p) in
theorem ac_act : Act_Cut p := by
  intro hC H0 F _ _ _ _ _ _ ρ V W L hP hV hS hW hWV hn hk h2
  have hy : FloorHypotheses L := ⟨hP, hW, h2⟩
  choose κ hκ using ac_ex hy
  obtain ⟨ι, i1, i2, i3, i4⟩ := ac_iota (p := p) L.h
  obtain ⟨θ, t1, t2, t3, t4, t5⟩ := ac_theta hy hn hk
  obtain ⟨dT, hd⟩ := exists_boundary_on_chain_classes L
  have hψ : ∀ (v : V) (y : W), θ v (L.ψ y) = L.ψ (conjAutOfNormalising hn v y) := fun v y => by
    rw [L.ψ_eq, L.ψ_eq, t2]; rfl
  have hsy : ∀ v : V, Continuous (θ v).symm := fun v => by
    have := t1 v⁻¹
    rw [map_inv] at this
    exact this
  choose τ0 u1 u2 u3 using fun v : V => exists_semilinear_map_on_chain_classes hy hκ (continuous_conjAutOfNormalising hn v) (hsy v) (hψ v)
  have Ds : ∀ j, cl L (Pi.single j 1) = cl L (κ (L.s j)) := fun j => (floor_chain_iff_class_eq hy hκ _ _).1 (floor_chain_generator j)
  have Dm : ∀ y y' : W, cl L (κ (y * y')) = cl L (κ y) + th p (L.ab y) • cl L (κ y') := fun y y' => by
    rw [← (floor_chain_iff_class_eq hy hκ _ _).1 (floor_chain_mul (hκ y) (hκ y')), map_add, map_smul, L.ψ_eq]
  have dD : ∀ y : W, dT (cl L (κ y)) = th p (L.ab y) - 1 := fun y => (hd _).trans (boundary_floor_chain (hκ y))
  have hti : ∀ (v : V) a, θ v (ι a) = ι (θ v a) := fun v a => by rw [i1, i1, t5]
  let τ : V →* AddMonoid.End (TT L) :=
    { toFun := τ0
      map_one' := AddMonoidHom.ext (ac_ext (τ0 1) (AddMonoidHom.id _) id (fun a x => by rw [u2, map_one]; rfl)
        (fun _ _ => rfl) fun j => by
          rw [Ds, u3, show conjAutOfNormalising hn 1 (L.s j) = L.s j from Subtype.ext (by simp [coe_conjAutOfNormalising])]; rfl)
      map_mul' := fun v v' => AddMonoidHom.ext (ac_ext (τ0 (v * v')) ((τ0 v).comp (τ0 v')) (θ (v * v')) (u2 _)
        (fun a x => by rw [AddMonoidHom.comp_apply, u2, u2, map_mul]; rfl) fun j => by
          rw [Ds, AddMonoidHom.comp_apply, u3, u3, u3,
            show conjAutOfNormalising hn (v * v') (L.s j) = conjAutOfNormalising hn v (conjAutOfNormalising hn v' (L.s j)) from
              Subtype.ext (by simp [coe_conjAutOfNormalising, mul_assoc])]) }
  choose o ho using Submodule.mkQ_surjective (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel})
  have hb : ∀ z w : L.P, L.d z = 0 → L.d w = 0 → L.b (o (cl L z)) (o (cl L w)) = L.b z w := fun z w hz hw => by
    obtain ⟨c, hc⟩ := ac_cl_eq.1 (ho (cl L z))
    obtain ⟨c', hc'⟩ := ac_cl_eq.1 (ho (cl L w))
    rw [hc, hc', ac_b_rel i1 i2 z w hz hw]
  refine ⟨{ θ := θ, τ := τ, ι := ι, D := fun y => cl L (κ y), dT := dT, bT := fun t t' => L.b (o t) (o t')
            θ_cont := t1, θ_th := t2, θ_W := t3, θ_aug := t4, ι_eq := i1, ι_th := i2, θ_ι := hti
            τ_smul := u2, τ_D := ?_, τ_W := ?_, Related_iff_class_eq := floor_chain_iff_class_eq hy hκ, D_s := fun j => (Ds j).symm
            D_mul := Dm, D_aug := fun l y k hl h => ac_aug hy l hl ((floor_chain_iff_class_eq hy hκ _ _).2 h)
            D_onto := ?_, degree_class := hd, degree_distinguished_class := dD, degree_action := ?_, bilinear_class := hb, bilinear_action := ?_, tf := chains_mod_relation_torsionFree hy }⟩
  · intro v y y' e
    rw [show y' = conjAutOfNormalising hn v y from Subtype.ext e]
    exact u3 v y
  · intro v w e
    refine ac_ext (τ0 v) (th p (L.ab w) • LinearMap.id - dT.smulRight (cl L (κ w)) :
      TT L →ₗ[padicIntMvPowerSeries p L.h] TT L).toAddMonoidHom id (fun a x => by rw [u2, t3 v (e ▸ w.2)]; rfl)
      (fun a x => map_smul (th p (L.ab w) • LinearMap.id - dT.smulRight (cl L (κ w)) :
        TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) a x) fun j => ?_
    show τ0 v _ = th p (L.ab w) • cl L (Pi.single j 1) - dT (cl L (Pi.single j 1)) • cl L (κ w)
    have e1 := Dm (conjAutOfNormalising hn v (L.s j)) w
    rw [show conjAutOfNormalising hn v (L.s j) * w = w * L.s j from Subtype.ext (by simp [coe_conjAutOfNormalising, e]), Dm, coe_conjAutOfNormalising, e,
      floor_map_conj] at e1
    rw [Ds, u3, dD, sub_smul, one_smul, eq_sub_of_add_eq e1.symm]
    abel
  · intro t ht
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ t
    obtain ⟨y, h0, h⟩ := ac_onto hy k ((hd k).symm.trans ht)
    exact ⟨y, h0, ((floor_chain_iff_class_eq hy hκ _ _).1 h).symm⟩
  · intro v t
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ t
    show dT (τ0 v (cl L k)) = _
    rw [u1, hd, hd, ac_T_d hκ (hψ v)]
  · intro v t t' ht ht'
    obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ t
    obtain ⟨k', rfl⟩ := Submodule.mkQ_surjective _ t'
    have hz := (hd k).symm.trans ht
    have hw := (hd k').symm.trans ht'
    show L.b (o (τ0 v (cl L k))) (o (τ0 v (cl L k'))) = θ v (L.b (o (cl L k)) (o (cl L k')))
    rw [u1, u1, hb _ _ (by rw [ac_T_d hκ (hψ v), hz, map_zero]) (by rw [ac_T_d hκ (hψ v), hw, map_zero]),
      hb _ _ hz hw]
    exact ac_T_b i1 i2 hy i3 i4 hκ (continuous_conjAutOfNormalising hn v) (hψ v) (hti v) (ac_deg hC hy hV hS hWV hn v) k k' hz hw

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
