import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Defs

namespace AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
noncomputable section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem sc_lc_pt {X : Type} [MulAction F X] (U : Subgroup F) (hU : IsOpen (U : Set F)) (b : X)
    (hb : ∀ f : F, f • b = b ↔ f ∈ U) (htr : ∀ x : X, ∃ f : F, f • b = x) (x : X) :
    IsLocallyConstant fun f : F => f • x := by
  obtain ⟨g, rfl⟩ := htr x
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro f
  have h : (fun f' : F => f' • g • b) ⁻¹' {f • g • b} = (fun f' : F => (f * g)⁻¹ * (f' * g)) ⁻¹' (U : Set F) := by
    ext f'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    rw [← hb, mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]
  rw [h]
  exact hU.preimage (by fun_prop)

theorem sc_lc_perm {X : Type} [Finite X] [MulAction F X] (h : ∀ x : X, IsLocallyConstant fun f : F => f • x) :
    IsLocallyConstant (MulAction.toPermHom F X) := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro f
  have h2 : (MulAction.toPermHom F X) ⁻¹' {MulAction.toPermHom F X f} =
      ⋂ x : X, (fun f' : F => f' • x) ⁻¹' {f • x} := by
    ext f'
    simp [Equiv.ext_iff]
  rw [h2]
  exact isOpen_iInter_of_finite fun x : X => h x _

theorem sc_quot_b (U : Subgroup F) (f : F) : f • ((1 : F) : F ⧸ U) = ((1 : F) : F ⧸ U) ↔ f ∈ U := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq]
  simp

theorem sc_quot_tr (U : Subgroup F) (x : F ⧸ U) : ∃ f : F, f • ((1 : F) : F ⧸ U) = x := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨f, by rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]⟩

theorem sc_ext {ι : Type} [Fintype ι] {e : ι → F} (he : FreeOn Finset.univ e) {P : Type} [Group P] [Finite P]
    (t t' : F →* P) (h : IsLocallyConstant t) (h' : IsLocallyConstant t') (hi : ∀ i : ι, t (e i) = t' (e i)) :
    t = t' :=
  (he P fun i : ι => t' (e i)).unique ⟨h, fun i _ => hi i⟩ ⟨h', fun _ _ => rfl⟩

theorem sc_dense [CompactSpace F] {ι : Type} [Fintype ι] {e : ι → F} (he : FreeOn Finset.univ e) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (hi : ∀ i : ι, e i ∈ V) (f : F) : f ∈ V := by
  have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hl := sc_lc_perm (sc_lc_pt V hV _ (sc_quot_b V) (sc_quot_tr V))
  obtain ⟨t, ⟨ht, hti⟩, -⟩ := he (V.map (MulAction.toPermHom F (F ⧸ V)))
    fun i : ι => ⟨_, Subgroup.mem_map_of_mem _ (hi i)⟩
  have h := sc_ext he ((Subgroup.subtype _).comp t) (MulAction.toPermHom F (F ⧸ V))
    (by rw [MonoidHom.coe_comp]; exact ht.comp _) hl fun i : ι => by
      rw [MonoidHom.comp_apply, hti i (Finset.mem_univ i)]; rfl
  obtain ⟨v, hv, hvf⟩ := (t f).2
  have h2 : MulAction.toPermHom F (F ⧸ V) v = MulAction.toPermHom F (F ⧸ V) f :=
    hvf.trans (DFunLike.congr_fun h f)
  have h3 : v • ((1 : F) : F ⧸ V) = f • ((1 : F) : F ⧸ V) := DFunLike.congr_fun h2 ((1 : F) : F ⧸ V)
  rw [← sc_quot_b, ← h3, sc_quot_b]
  exact hv

end
end AbsoluteGrothendieck.CurveGroupType.SchreierSpanningTrees
