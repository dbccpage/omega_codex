import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.GlobalClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ContinuousCocycles
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Conditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
open Matrix Function Module
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines Submodule Tate
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R : Type} [NormedCommRing R] [NormedAlgebra C R] (X : Geo S) (χ : S.X) (W : MatRep X.K.toSubgroup ν R) {T : Set (Place p)}

local notation "𝐫" => IsJet.r (C := C) (A := A)

def PointedIwasawaAlgebra (_ : S.X) : Type := Iwasawa X.Λ S.G
instance : CommRing (PointedIwasawaAlgebra X χ) := inferInstanceAs (CommRing (Iwasawa X.Λ S.G))
instance : CA.IsCNL (PointedIwasawaAlgebra X χ) := show CA.IsCNL (Iwasawa X.Λ S.G) from {}
instance algA : Algebra (PointedIwasawaAlgebra X χ) A := RingHom.toAlgebra (R := PointedIwasawaAlgebra X χ) (X.point.evHom (p := p) χ)
instance algC : Algebra (PointedIwasawaAlgebra X χ) C := ((𝐫).toRingHom.comp (algebraMap (PointedIwasawaAlgebra X χ) A)).toAlgebra

theorem atPoint : AtPoint (PointedIwasawaAlgebra X χ) X.T (twr X X.ι χ) ∧ AtPoint (PointedIwasawaAlgebra X χ) X.T (twr X X.ι₀ χ) := by
  have c : IsCont (Iwasawa X.Λ S.G) fun g => (Iwasawa.univChar X.Λ S.G g).1 := isCont_char_iff.2 fun n => by
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar S.G _ (PComplete.mem_maximalIdeal p X.Λ) n
    rw [Iwasawa.maximalIdeal_eq]; exact Filter.mem_of_superset U.mem_nhds_one hU
  have r : X.univ.IsRep (Iwasawa X.Λ S.G) X.T := (((X.rep.mono X.sub).base _).extend _).twist (c.comp X.tor.continuous)
    fun g m => (congrArg _ (X.tor_unr g m)).trans (map_one (Iwasawa.univChar X.Λ S.G))
  have e : X.univ.map (X.point.evHom (p := p) χ) = twr X X.ι χ := by
    ext g i j
    simp only [Geo.univ, MatRep.map_apply, MatRep.twist_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, twistedRep_apply, MonoidHom.comp_apply,
      IsPoint.evHom_apply, show ∀ g, (Iwasawa.univChar X.Λ S.G g).1 = Iwasawa.of X.Λ g from fun _ => rfl]
    rw [mul_comm, ev_single (p := p)]; rfl
  obtain ⟨U, r, e⟩ : ∃ U : MatRep X.K.toSubgroup ν (PointedIwasawaAlgebra X χ), U.IsRep (PointedIwasawaAlgebra X χ) X.T ∧ U.base A = twr X X.ι χ := ⟨X.univ, r, e⟩
  have e' : U.base C = twr X X.ι₀ χ := MonoidHom.ext fun g => by rw [← twistedRep_map_reduction, ← e]; rfl
  have pt : IsPoint (algebraMap (PointedIwasawaAlgebra X χ) A) := X.point.isPoint_evHom (p := p) χ
  refine ⟨e ▸ .base pt r, e' ▸ .base ?_ r⟩
  obtain ⟨M, s, a, b, le⟩ := pt
  exact ⟨M, s, a, b, fun k x m => (AlgHom.norm_apply_le_self 𝐫 _).trans (le k x m)⟩

theorem epsChar_co (g) : (epsChar X.K.toSubgroup (PointedIwasawaAlgebra X χ) C g : C) = S.eps (X.tor g) := by
  have a := (atPoint X χ).2
  obtain ⟨ψ⟩ := padicHom_nonempty (A := PointedIwasawaAlgebra X χ) a.rep.p_mem
  rw [epsChar_eq a.rep.p_mem ψ, X.eps_eq]
  exact congrFun (PadicInt.denseRange_natCast.equalizer (h := fun x : ℤ_[p] => algebraMap ℚ_[p] C x)
    (continuous_of_isCont a.point ((IsCont.padic a.rep.p_mem ψ continuous_id).algebraMap C))
    ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val) (by ext; simp)) _

theorem exists_decEquiv (u) : ∃ e : Loc X.K.toSubgroup (X.place u) ≃* S.H u, Continuous e ∧ ∀ g, toK g = X.dec u (e g) := by
  let f : S.H u →* Loc X.K.toSubgroup (X.place u) := (X.K.toSubgroup.subtype.comp (X.dec u).toMonoidHom).codRestrict _
    fun g => ⟨(X.dec_range u _).2 ⟨g, rfl⟩, (X.dec u g).2⟩
  let e := MulEquiv.ofBijective f ⟨fun a b e => X.dec_injective u (congrArg toK e),
    fun g => ((X.dec_range u (toK g)).1 g.2.1).imp fun _ e => Subgroup.inclusion_injective inf_le_right e⟩
  have : CompactSpace (S.H u) := isCompact_iff_compactSpace.1 (S.K u).fixingSubgroup_isClosed.isCompact
  exact ⟨e.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) ((X.dec u).continuous.subtype_val.subtype_mk _),
    fun g => congrArg toK (e.apply_symm_apply g).symm⟩

def decEquiv (u) := (exists_decEquiv X u).choose
theorem toK_eq_dec (u g) : toK g = X.dec u (decEquiv X u g) := (exists_decEquiv X u).choose_spec.2 g

def toLoc : S.V R →ₗ[R] ∀ u, Loc X.K.toSubgroup (X.place u) → ν → R := ⟨⟨fun z u g => cpt u z (decEquiv X u g), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem toLoc_apply (z : S.V R) (u g) : toLoc X z u g = cpt u z (decEquiv X u g) := rfl

def cnd (N : Submodule R (S.V R)) : Submodule R (∀ u, Loc X.K.toSubgroup (X.place u) → ν → R) := D.Cond.Bd W X.place ⊔ N.map (toLoc X)

theorem card_slot : Fintype.card S.Slot = (∑ u, S.a u) * Fintype.card ν ∧ X.K.toSubgroup.index = 2 * ∑ u, S.a u :=
  ⟨by simp [Fintype.sum_prod_type, ← Finset.mul_sum, mul_comm (∑ _, _)], by
    rw [← Selmer.sum_pDeg_level (isLevel_pPlaces _) X.reps]; simp [Dual.pDeg, X.reps.mem, X.degree, Finset.mul_sum]⟩

variable {X χ W}

theorem mem_bd (c : ∀ u, S.H u → ν → R) : (fun u g => c u (decEquiv X u g)) ∈ D.Cond.Bd W X.place ↔ ∀ u, c u ∈ Cob fun g => W (X.dec u g) := by
  refine Set.mem_univ_pi.trans (forall_congr' fun u => exists_congr fun t => ?_)
  rw [eq_comm, funext_iff, (decEquiv X u).surjective.forall]
  simp only [← toK_eq_dec]; rfl

theorem mem_condition_iff_sub_mem {N y} : y ∈ cnd X W N ↔ ∃ z ∈ N, y - toLoc X z ∈ D.Cond.Bd W X.place := mem_sup.trans
  ⟨by rintro ⟨b, hb, _, ⟨z, m, rfl⟩, rfl⟩; exact ⟨z, m, by rwa [add_sub_cancel_right]⟩, fun ⟨z, m, b⟩ => ⟨_, b, _, ⟨z, m, rfl⟩, by simp⟩⟩

theorem locs_mem_condition_iff {N h} : D.Cond.locs X.place h ∈ cnd X W N ↔ ∃ z ∈ N, (h, z) ∈ Cls X W := by
  refine mem_condition_iff_sub_mem.trans (exists_congr fun z => and_congr_right' ?_)
  have := mem_bd (W := W) fun u g => h (X.dec u g) - cpt u z g
  simp only [← toK_eq_dec] at this
  exact this.trans (forall_congr' fun u => exists_congr fun t => forall_congr' fun g => sub_eq_iff_eq_add')

section
variable {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [Algebra Λ R] [NormOneClass R] [IsUltrametricDist R] (a : AtPoint Λ T W) (l : IsLevel X.K.toSubgroup T)
include a l

theorem mem_sel_iff_cocycles {y h} : h ∈ sel X W T y ↔ h ∈ W.cocycles Λ T ∧ D.Cond.locs X.place h ∈ cnd X W (span R (.range y)) :=
  (and_congr (a.mem_cocycles X.complex l) locs_mem_condition_iff).symm

theorem isCond {y : S.Slot → S.V R} (c : ∀ k u, cpt u (y k) ∈ Blk.cocycles fun g => W (X.dec u g)) :
    D.Cond.IsCond Λ W T (pPlaces p) (cnd X W (span R (.range y))) := by
  have (u : S.ι) : cnd X W (span R (.range y)) ≤ (W.localOneCocycles Λ (X.place u)).comap (.proj u) := by
    refine sup_le (fun x m => ?_) (map_le_iff_le_comap.2 (span_le.2 (Set.range_subset_iff.2 fun k => a.mem_locZ1.2
      ⟨(c k u).1.comp (exists_decEquiv X u).choose_spec.1, fun x y => by simp [toLoc_apply, toK_eq_dec, (c k u).2]⟩)))
    obtain ⟨t, e⟩ := m u trivial
    show x u ∈ W.localOneCocycles Λ _
    exact e ▸ (a.rep.isTate _).cobd_mem t
  exact ⟨X.complex, l, a.rep, (isLevel_pPlaces _).stable, l.pPlaces_subset, X.reps, fun x m u => this u m, le_sup_left⟩
end

variable {η : X.K.toSubgroup →ₜ* Cˣ} (o : ∀ g, η g ^ p = 1) {x : S.Pos A}
include o

theorem locallyConstant : IsLocallyConstant η := by
  have : Continuous fun g => (⟨η g, o g⟩ : rootsOfUnity p C) := η.continuous.subtype_mk _
  exact ((IsLocallyConstant.iff_continuous _).2 this).comp Subtype.val

variable (χ) in
theorem atPoint_reducedRepTwist (le : X.T ⊆ T) (unr : ∀ g ∈ inertiaOff X.K.toSubgroup T, η g = 1) : AtPoint (PointedIwasawaAlgebra X χ) T (reducedRepTwist X χ η) :=
  ((atPoint X χ).2.mono le).twist ((locallyConstant o).comp Units.val)
    (fun g => (isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, congrArg Units.val (o g)⟩).norm_eq_one.le) unr

variable (c : χ ∈ S.clean)
include c

theorem localInv_bot (u) : localInv (reducedRepTwist X χ η).lin (X.place u) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun t h => base_fix' X c o u t (h _ ((X.dec_range u _).2 ⟨_, rfl⟩))

theorem le_of_condition_le {N N'} (a : N ≤ normalisedSemilocalCocycles X (reducedRepTwist X χ η)) (b : N' ≤ normalisedSemilocalCocycles X (reducedRepTwist X χ η)) (le : cnd X (reducedRepTwist X χ η) N ≤ cnd X (reducedRepTwist X χ η) N') : N ≤ N' := by
  intro z m
  obtain ⟨y, n, h⟩ := mem_condition_iff_sub_mem.1 (le (mem_sup_right ⟨z, m, rfl⟩))
  rwa [sub_eq_zero.1 (eq_zero_of_mem_normalisedSemilocalCocycles c o (sub_mem (a m) (b n)) ((mem_bd _).1 h))]

variable (m : span C (.range (S.vec₀ x)) ≤ normalisedSemilocalCocycles X (reducedRepTwist X χ η)) (ind : LinearIndependent C (S.vec₀ x))
include m ind

theorem finrank_condition_span : finrank C (cnd X (reducedRepTwist X χ η) (span C (.range (S.vec₀ x)))) = Fintype.card S.Slot + finrank C (D.Cond.Bd (reducedRepTwist X χ η) X.place) := by
  have := FiniteDimensional.span_of_finite C (Set.finite_range (S.vec₀ x))
  have : FiniteDimensional C (D.Cond.Bd (reducedRepTwist X χ η) X.place) := Module.Finite.iff_fg.2 (fg_pi fun u => Module.Finite.iff_fg.1 inferInstance)
  have inj : Injective (toLoc X (R := C)) := fun y z e => funext fun b => funext ((decEquiv X b.1).surjective.forall.2 fun g => congrFun₃ e b.1 g b.2)
  rw [← finrank_span_eq_card ind, (equivMapOfInjective _ inj _).finrank_eq, add_comm, ← finrank_sup_add_finrank_inf_eq,
    (Submodule.eq_bot_iff (_ ⊓ _)).2, finrank_bot]; rfl
  rintro _ ⟨b, z, h, rfl⟩
  rw [eq_zero_of_mem_normalisedSemilocalCocycles c o (m h) ((mem_bd _).1 b), map_zero]

theorem isRegular (a : AtPoint (PointedIwasawaAlgebra X χ) T (reducedRepTwist X χ η)) (l : IsLevel X.K.toSubgroup T)
    (tame : ∀ w ∈ T \ pPlaces p, ∃ g : X.K.toSubgroup, g.1 ∈ w.D ∧ η g = 1 ∧ IsUnit (X.tw X.ι (χ / S.eps) g - 1)) :
    D.Cond.IsRegular (PointedIwasawaAlgebra X χ) (reducedRepTwist X χ η) T (pPlaces p) (cnd X (reducedRepTwist X χ η) (span C (.range (S.vec₀ x)))) := by
  have key {g t} (e : η g = 1) (u : IsUnit (twr X X.ι₀ (χ / S.eps) g - 1)) (h : ((reducedRepTwist X χ η).tate (PointedIwasawaAlgebra X χ)).lin g⁻¹ t = t) : t = 0 := by
    have : (reducedRepTwist X χ η).tate (PointedIwasawaAlgebra X χ) g⁻¹ = (twr X X.ι₀ (χ / S.eps) g)ᵀ := by
      rw [MatRep.tate_apply, epsChar_co, twistedRep_apply, show (χ / S.eps) (X.tor g) = χ (X.tor g) / S.eps (X.tor g) from rfl]
      simp [e, twistedRep_apply, smul_smul, div_eq_inv_mul]
    rw [MatRep.lin_apply, this, mulVec_transpose] at h
    exact vecMul_injective_of_isUnit u (by simp [vecMul_sub, h])
  refine ⟨isCond a l fun k u => (m (subset_span ⟨k, rfl⟩) u).1, ?_, fun w m => (Submodule.eq_bot_iff _).2 fun t h => ?_,
    (Submodule.eq_bot_iff _).2 fun t h => base_fix' X c o S.v t (h _), (Submodule.eq_bot_iff _).2 fun t h => key (g := X.τ ^ p) (by simp [o]) ?_ (h _)⟩
  · have := D.Cond.finrank_Bd (reducedRepTwist X χ η) X.place
    rw [Finset.sum_eq_zero fun u _ => by rw [localInv_bot o c, finrank_bot], add_zero] at this
    rw [finrank_condition_span o c m ind, this, Selmer.sum_pDeg_level (isLevel_pPlaces _) X.reps, (card_slot X).1, (card_slot X).2, Nat.mul_div_cancel_left _ two_pos]
    ring
  · obtain ⟨g, d, e, u⟩ := tame w m
    have := u.map (𝐫).mapMatrix
    rw [map_sub, map_one] at this
    exact key e (twistedRep_map_reduction X g ▸ this) (h _ (w.D.inv_mem d))
  · have : (χ / S.eps) (X.tor X.τ) = χ (X.tor X.τ) := div_eq_self.2 (Units.ext ((X.eps_eq _).trans (by simp [eps_τ X X.τ_mem])))
    rw [map_pow, twistedRep_inertia_eq_scalar X X.τ_mem, this, ← Algebra.algebraMap_eq_smul_one, ← map_pow, ← (algebraMap C _).map_one, ← map_sub]
    exact (sub_ne_zero.2 fun e => X.clean_τ χ c (isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, Units.ext e⟩)).isUnit.map _

end ArtinSoluble.L.Crys.CrystallineAscent
