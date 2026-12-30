import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.InertiaFrobeniusChebotarev
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par
open LocalCorrespondence (lf WD)

variable {F : Fld} [NumberField F] {n : ℕ}

theorem emb_diff {L : Type} [Field L] [CharZero L] (i i' : Qb →+* L) (h : ∀ a : F, i' a = i a) :
    ∃ s ∈ Gal F, ∀ z, i' z = i (s z) := by
  letI : Algebra Qb L := i.toAlgebra
  haveI : IsScalarTower ℚ Qb L := IsScalarTower.of_algebraMap_eq fun q => (i.toRatAlgHom.commutes q).symm
  let s : AbsGaloisRat := AlgEquiv.ofBijective (AlgHom.restrictNormal' i'.toRatAlgHom Qb).toAlgHom (AlgEquiv.bijective _)
  have hs : ∀ z, i (s z) = i' z := fun z => AlgHom.restrictNormal_commutes i'.toRatAlgHom Qb z
  refine ⟨s, fun a => i.injective ?_, fun z => (hs z).symm⟩
  show i (s (a : Qb)) = i (a : Qb)
  rw [hs, h]

theorem trace_conj (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) {s g : AbsGaloisRat} (hs : s ∈ Gal F) (hg : g ∈ Gal F) :
    (ρ (s * g * s⁻¹)).val.trace = (ρ g).val.trace := by
  rw [hρ.1 _ (mul_mem hs hg) _ (inv_mem hs), hρ.1 _ hs _ hg, rho_inv ρ hρ hs, Units.val_mul, Units.val_mul,
    Matrix.trace_units_conj]

theorem charpoly_conj (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) {s g : AbsGaloisRat} (hs : s ∈ Gal F) (hg : g ∈ Gal F) :
    (ρ (s * g * s⁻¹)).val.charpoly = (ρ g).val.charpoly := by
  rw [hρ.1 _ (mul_mem hs hg) _ (inv_mem hs), hρ.1 _ hs _ hg, rho_inv ρ hρ hs, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem conj_ex (w : InfinitePlace F) (hw : w.IsReal) : ∃ (c : AbsGaloisRat) (j : Qb →+* ℂ), c ∈ Gal F ∧
    (∀ z, j (c z) = star (j z)) ∧ w = InfinitePlace.mk (j.comp (algebraMap F Qb)) := by
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.e_ranks.ext_emb F w.embedding
  obtain ⟨c, hc0⟩ := ArtinGaloisProofs.e_ranks.img j (starRingAut : ℂ ≃+* ℂ)
  refine ⟨c, j, fun a => j.injective ?_, hc0, ?_⟩
  · show j (c (a : Qb)) = j (a : Qb)
    rw [show j (c (a : Qb)) = star (j (a : Qb)) from hc0 _, hj]
    exact RingHom.congr_fun (InfinitePlace.isReal_iff.1 hw) a
  · rw [show j.comp (algebraMap F Qb) = w.embedding from RingHom.ext hj, InfinitePlace.mk_embedding]

theorem conj_uniq (w : InfinitePlace F) (hw : w.IsReal) {c c' : AbsGaloisRat} {j j' : Qb →+* ℂ}
    (hj : ∀ z, j (c z) = star (j z)) (hj' : ∀ z, j' (c' z) = star (j' z))
    (hjw : w = InfinitePlace.mk (j.comp (algebraMap F Qb))) (hjw' : w = InfinitePlace.mk (j'.comp (algebraMap F Qb))) :
    ∃ s ∈ Gal F, c' = s * c * s⁻¹ := by
  have e : ∀ (i : Qb →+* ℂ), w = InfinitePlace.mk (i.comp (algebraMap F Qb)) → ∀ a : F, i a = w.embedding a := by
    intro i hi a
    have hr := InfinitePlace.isReal_iff.1 hw
    rcases InfinitePlace.mk_eq_iff.1 (hi.symm.trans w.mk_embedding.symm) with h | h
    · exact RingHom.congr_fun h a
    · rw [ComplexEmbedding.isReal_iff] at hr
      have := RingHom.congr_fun (congrArg ComplexEmbedding.conjugate h) a
      rw [hr] at this
      simpa [ComplexEmbedding.conjugate] using this
  obtain ⟨s, hs, hsz⟩ := emb_diff (F := F) j j' fun a => (e j' hjw' a).trans (e j hjw a).symm
  refine ⟨s⁻¹, inv_mem hs, AlgEquiv.ext fun z => j'.injective ?_⟩
  rw [hj', hsz z, ← hj, hsz, inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  exact congrArg j (s.apply_symm_apply (c (s z))).symm

theorem exists_ofArtin (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) : ∃ A, OfArtin F ρ A := by
  obtain ⟨L, hLf, -, hL⟩ := level ρ hρ
  choose i hi using fun v : RamanujanSelberg.Pl F => ArtinGaloisProofs.e_loc3.over_ex v
  choose U hfin hU using fun v : RamanujanSelberg.Pl F => ArtinGaloisProofs.e_loc3.res_ex hρ (hi v)
  let W : ∀ v : RamanujanSelberg.Pl F, WD (lf v) n := fun v =>
    ⟨(U v).ρ, 0, (U v).smooth, IsNilpotent.zero, fun w => by simp, (U v).ss⟩
  choose c j hc hcj hjw using fun (w : InfinitePlace F) (hw : w.IsReal) => conj_ex w hw
  have hunr : ∀ᶠ v in Filter.cofinite, (W v).Unr := by
    filter_upwards [inert (F := F) L] with v hv
    refine ⟨rfl, eq_top_iff.2 fun y _ => ?_⟩
    simp only [WD.inv, Submodule.mem_iInf]
    intro w hw
    obtain ⟨g, hg, -⟩ := ArtinGaloisProofs.e_loc3.img_ex (hi v) w
    simp [W, hU v w g hg, hL g (hv (i v) (hi v) w g hg hw)]
  let A : Fam F :=
    { n := n
      fin := W
      re := fun w hw => (ρ (c w hw)).val.charpoly.roots.map fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))
      co := fun _ _ => Multiset.replicate n ((0 : ℤ), (0 : ℂ))
      dimR := fun w hw => by
        rw [Multiset.map_map]
        have e : ∀ z : ℂ, ((fun c : SymmetricPowerDeduction.RI × ℝ => SymmetricPowerDeduction.RI.dim c.1) ∘ fun z => ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))) z = 1 :=
          fun z => rfl
        rw [Multiset.map_congr rfl fun z _ => e z, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
          IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      dimC := fun w hw => Multiset.card_replicate _ _
      unr := hunr }
  refine ⟨A, rfl, fun v i' hi' => ⟨rfl, fun w g hg => ?_⟩, fun w hw c' j' hc' hj' hjw' => ?_, fun w hw => rfl⟩
  · obtain ⟨g₀, hg₀, hg₀F⟩ := ArtinGaloisProofs.e_loc3.img_ex (hi v) w
    obtain ⟨s, hs, hsz⟩ := emb_diff (F := F) (i v) i' fun a => (hi' a).trans (hi v a).symm
    have e : g = s⁻¹ * g₀ * s⁻¹⁻¹ := ArtinGaloisProofs.e_loc3.img_uniq hg fun z => by
      rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hsz, hsz z, ← hg₀]
      exact congrArg (i v) (s.apply_symm_apply _)
    show (W v).tr w = _
    rw [e, trace_conj ρ hρ (inv_mem hs) hg₀F, WD.tr]
    show ((U v).ρ w).trace = _
    rw [hU v w g₀ hg₀]
  · obtain ⟨s, hs, rfl⟩ := conj_uniq w hw (hcj w hw) hj' (hjw w hw) hjw'
    show Multiset.map _ _ = _
    rw [charpoly_conj ρ hρ hs (hc w hw)]

theorem ofArtin_trace_eq {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A : Fam F} (h : OfArtin F ρ A) {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb}
    (hi : RegularReciprocity.St.Over v i) {w : (lf v).W} {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsWeilGroupImage i w g) : (A.fin v).tr w = (ρ g).val.trace :=
  (h.2.1 v i hi).2 w g hg

end ArtinGaloisProofs.ArtinFiniteLevels
end
