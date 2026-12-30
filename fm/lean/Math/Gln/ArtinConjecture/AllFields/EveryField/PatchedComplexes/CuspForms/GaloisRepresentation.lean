import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.UnramifiedFactorization
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ArtinMap
import Gln.ArtinConjecture.AllFields.Assembly.ConstantLimitField
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.CuspForm
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.FixedLevelGaloisRepresentation
open ArtinSoluble Polynomial IsLocalRing Topology
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
  {E : ImagQuad p} {F : Fld E} (𝔫 : Num F) {S : F.Lev} (j : O →ₐ[ℤ_[p]] PadicAlgCl p) (ρ : DworkFamily.St.Rep p N) (r : MatRep F.G (Fin N) O)

open Cardinal in
variable (p O) in
theorem exists_emb : ∃ (_ : PadicAlgCl p ≃+* ℂ) (j : O →ₐ[ℤ_[p]] PadicAlgCl p), Function.Injective j := by
  have le : #ℚ_[p] ≤ 𝔠 := by
    refine (Cardinal.mk_le_of_surjective (f := fun s => (CauSeq.Completion.mk s : ℚ_[p])) fun x =>
      Quotient.inductionOn (x : CauSeq.Completion.Cauchy (padicNorm p)) fun s => ⟨s, rfl⟩).trans ((Cardinal.mk_subtype_le _).trans (le_of_eq ?_))
    rw [← Cardinal.power_def, Cardinal.mkRat, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  have card : #(PadicAlgCl p) = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans (max_le le Cardinal.aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective))
  obtain ⟨ι⟩ : Nonempty (PadicAlgCl p ≃+* ℂ) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [card]; exact Cardinal.aleph0_lt_continuum) (Cardinal.eq.1 (by rw [card, Cardinal.mk_complex]))
  have k (W : Type) [CommRing W] [IsDomain W] [CharZero W] [Algebra ℤ_[p] W] : FaithfulSMul ℤ_[p] W :=
    (faithfulSMul_iff_algebraMap_injective ..).2 <| (injective_iff_map_eq_zero _).2 fun a z => by_contra fun n => by
      rw [PadicInt.unitCoeff_spec n, map_mul, ((Units.isUnit _).map _).mul_right_eq_zero] at z
      simp [NeZero.ne p] at z
  have := k O; have := k (PadicAlgCl p)
  have j : O →ₐ[ℤ_[p]] PadicAlgCl p := IsAlgClosed.lift
  exact ⟨ι, j, (RingHom.injective_iff_ker_eq_bot j).2 (Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[p]) (Ideal.ext fun a =>
    (j.commutes a).congr_left.trans (FaithfulSMul.algebraMap_eq_zero_iff ..)))⟩

theorem norm_le (x : O) : ‖j x‖ ≤ 1 := by
  let V := (Valued.v (R := PadicAlgCl p)).integer
  let _ : Algebra ℤ_[p] V := ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict V fun a =>
    show ‖algebraMap ℤ_[p] (PadicAlgCl p) a‖ ≤ 1 from (PadicAlgCl.norm_extends p a.1).trans_le a.2).toAlgebra
  have : IsScalarTower ℤ_[p] V (PadicAlgCl p) := .of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers _).mem_of_integral (((IsIntegral.of_finite ℤ_[p] x).map j).tower_top (A := V))

theorem exists_pow {a : O} (h : a ≠ 0) : ∃ k : ℕ, ∀ x ∈ maximalIdeal O ^ k, a ∣ x :=
  (exists_maximalIdeal_pow_eq_of_principal O (IsPrincipalIdealRing.principal _) (.span {a}) (mt Ideal.span_singleton_eq_bot.1 h)).imp fun _ e _ m => Ideal.mem_span_singleton.1 (e.ge m)

theorem continuous {T : Type} [TopologicalSpace T] {f : T → O} (h : IsCont O f) : Continuous fun t => j (f t) := Metric.continuous_iff'.2 fun t ε pos => by
  obtain ⟨c, lt⟩ := exists_pow_lt_of_lt_one pos (show ‖(p : PadicAlgCl p)‖ < 1 by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one)
  obtain ⟨k, H⟩ := exists_pow (pow_ne_zero c (NeZero.ne (p : O)))
  filter_upwards [isCont_self_iff.1 h k t] with s m
  obtain ⟨a, e⟩ := H _ m
  rw [dist_eq_norm, ← map_sub, e, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_le j a)).trans_lt lt

theorem mem_G {g : 𝔾 p} : g ∈ F.G ↔ toAbsoluteGalois p g ∈ DworkFamily.St.Gal 𝔫.fld := by rw [Fld.G, 𝔫.eq]; rfl
theorem mem {g} (m : g ∈ DworkFamily.St.Gal 𝔫.fld) : ofAbsGaloisRat p g ∈ F.G := by rwa [mem_G 𝔫, toAbsGaloisRat_ofAbsGaloisRat]

theorem isFrob {K : IntermediateField ℚ Qb} [NumberField K] (hK : F.K = .ofField p K) {P : QPlace} {g : GQ} (h : DworkFamily.St.IsFrob K P.ideal g⁻¹) :
    (Place.ofQ p P).IsFrob F.G (ofAbsGaloisRat p g) := by
  have d : WeilDeligneTheory.IsDeg K P.ideal g⁻¹ 1 := WeilDeligneTheory.frob_iff.1 h
  have d : WeilDeligneTheory.IsDeg K P.ideal g (-1) := d.inv
  exact StageFunctoriality.isFrob_seq ((F.field_const hK).mono fun m e => by subst e; exact ArtinSoluble.C.Zeta.ArtinReciprocity.isFrob d)

def IsTransportedRepresentation : Prop := ∀ g (m : ofAbsGaloisRat p g ∈ F.G), (ρ g).1 = (r ⟨_, m⟩).map j.toRingHom

theorem exists_of : ∃ ρ, IsTransportedRepresentation j ρ r :=
  ⟨fun g => if m : ofAbsGaloisRat p g ∈ F.G then (j.toRingHom.mapMatrix.toMonoidHom.comp r).toHomUnits ⟨_, m⟩ else 1, fun _ m => congrArg Units.val (dif_pos m)⟩

variable {j ρ r}
section
variable (o : IsTransportedRepresentation j ρ r) (h : r.IsRep O S.set)
include o h

theorem IsTransportedRepresentation.rep_toGaloisRat_eq_map (𝔫 : Num F) (fx : ∀ w ∈ S, w.IsFixed) (g : F.G) : (ρ (toAbsoluteGalois p g)).1 = (r g).map j.toRingHom := by
  have fix {H : Subgroup (𝔾 p)} (c : IsClosed (H : Set (𝔾 p))) (u : ∀ w ∉ S.set, w.I ⊓ F.G ≤ H) : IsFixedField H := fun g e =>
    (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, c⟩).ge <| Subgroup.mem_sInf.2 fun M k => by
      have : IsFixedField (OpenSubgroup.mk M k.1).toSubgroup := isFixedField_of_unramOutside (K := F.K)
        (fun g e => (mem_G 𝔫).2 (by rw [e]; exact Subgroup.one_mem _)) S.isLevel.1 fx fun w n => (u w n).trans k.2
      exact this g e
  have c : IsClosed (r.ker : Set F.G) := by
    convert isClosed_iInter fun i => isClosed_iInter fun k => (h.2 i k).isClosed_eq (.const ((1 : Matrix _ _ O) i k))
    ext; simp [sub_eq_zero, Matrix.ext_iff]
  refine (o _ (mem 𝔫 ((mem_G 𝔫).1 g.2))).trans (congrArg (Matrix.map · _) ?_)
  exact r.eq_iff.2 <| (Subgroup.mem_map_iff_mem F.G.subtype_injective).1 <| fix (H := r.ker.map F.G.subtype)
    (F.K.isClosed.isClosedMap_subtype_val _ c) (fun w n g m => ⟨⟨g, m.2⟩, h.unr _ ⟨w, n, m.1⟩, rfl⟩) _ (by simp)

theorem IsTransportedRepresentation.isRep (fx : ∀ w ∈ S, w.IsFixed) : DworkFamily.St.IsRep 𝔫.fld ρ := by
  refine ⟨fun a m b n => Units.ext ?_, continuousOn_iff_isClosed.2 fun C c => ?_⟩
  · rw [Units.val_mul, o a (mem 𝔫 m), o b (mem 𝔫 n), o (a * b) (mem 𝔫 (Subgroup.mul_mem _ m n)), ← Matrix.map_mul, ← map_mul]
    exact congrArg (fun g => (r g).map _) (Subtype.ext (map_mul ..))
  have k : Continuous fun g : F.G => (r g).map j.toRingHom := continuous_matrix fun i k => continuous j (h.2 i k)
  refine ⟨_, ((map_continuous (ArtinSoluble.toAbsoluteGalois p)).isClosedMap.comp F.K.isClosed.isClosedMap_subtype_val) _ (c.preimage k), Set.ext fun g => and_congr_left fun m => ⟨fun a => ?_, ?_⟩⟩
  · exact ⟨⟨_, mem 𝔫 m⟩, Set.mem_of_eq_of_mem (s := C) (o g (mem 𝔫 m)).symm a, toAbsGaloisRat_ofAbsGaloisRat g⟩
  · rintro ⟨g, a, rfl⟩; exact Set.mem_of_eq_of_mem (s := C) (o.rep_toGaloisRat_eq_map h 𝔫 fx g) a

theorem IsTransportedRepresentation.unrAt {P : QPlace} (n : Place.ofQ p P ∉ S) : RegularReciprocity.St.UnrAt 𝔫.fld P.ideal ρ := fun g m => Units.ext <| by
  rw [o g (mem 𝔫 m.2), h.unr _ ⟨_, n, Place.ofAbsGaloisRat_mem_I_ofQ.2 m.1⟩]; simp

theorem IsTransportedRepresentation.frob {P : QPlace} (n : Place.ofQ p P ∉ S) {g} (f : DworkFamily.St.IsFrob 𝔫.fld P.ideal g⁻¹) (ι : PadicAlgCl p →+* ℂ) :
    (ρ g).1.charpolyRev.map ι = (r (Gal.frob (RatioDeterminant.pr 𝔫 (RatioDeterminant.un 𝔫 P)))).charpolyRev.map (ι.comp j.toRingHom) := by
  have f := isFrob 𝔫.eq f
  rw [o g f.1, Amitsur.charpolyRev_map, map_map, RatioDeterminant.proj_unitOfPlace_eq_prime]
  have k := f.smul (F.mover_mem (.ofQ p P))
  rw [F.mover_smul] at k
  let a : F.G := ⟨_, F.mover_mem (.ofQ p P)⟩
  have : r (Gal.frob (F.prime (.ofQ p P))) = r (a * ⟨_, f.1⟩ * a⁻¹) := r.eq_iff.2
    (h.unr _ ⟨_, fun m => n (S.prime_mem_primes.1 (S.mem_primes.2 m)), (k.isFrob_iff.1 (Gal.isFrob_frob _)).1⟩)
  rw [this, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]
end

theorem irr_aux {L : Type} [Field L] (j : O →+* L) {s : Set (Matrix (Fin N) (Fin N) O)} {c} (ne : j c ≠ 0) (sp : ∀ m, c • m ∈ Submodule.span O s)
    {V : Submodule L (Fin N → L)} (h : ∀ m ∈ s, ∀ v ∈ V, m.map j *ᵥ v ∈ V) (b : V ≠ ⊥) : V = ⊤ := by
  obtain ⟨v, hv, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  obtain ⟨l, hl⟩ := Function.ne_iff.1 n
  have k {m} (hm : m ∈ Submodule.span O s) : m.map j *ᵥ v ∈ V := by
    induction hm using Submodule.span_induction with
    | mem x hx => exact h x hx v hv
    | zero => simp
    | add a b _ _ x y => rw [Matrix.map_add _ j.map_add, Matrix.add_mulVec]; exact add_mem x y
    | smul a m _ x => rw [Matrix.map_smul' _ _ _ j.map_mul, Matrix.smul_mulVec]; exact V.smul_mem _ x
  refine (V.eq_top_iff_forall_basis_mem (Pi.basisFun L _)).2 fun i => (V.smul_mem_iff (mul_ne_zero ne hl)).1 ?_
  convert k (sp (.single i l 1)) using 1
  ext a; simp [Matrix.single_mulVec, Pi.single_apply, Function.update_apply]

theorem bal {e : Eig (N + 1) S O} (ι : PadicAlgCl p ≃+* ℂ) (inj : Function.Injective j) (irr : e.IsIrr) :
    ∃ w, ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight (E := 𝔫.fld) w (N + 1) fun v => heckeEigenvalue₂ v ((e.hecke (RatioDeterminant.pr 𝔫 v)).map (ι.toRingHom.comp j.toRingHom)) := by
  obtain ⟨r, h : r.IsRep O (Gal.wildLev F).set, ⟨c, ne, sp⟩, he⟩ := irr
  obtain ⟨ρ, o⟩ := exists_of j r
  have fx : ∀ w ∈ Gal.wildLev F, w.IsFixed := fun _ m => ⟨p, m⟩
  refine ArtinAllFieldsProofs.P3_11.irreducibleBalancedGaloisChar_of ArtinAllFieldsProofs.P3_11.galoisCharChebotarev_holds ArtinAllFieldsProofs.P3_11.galoisCharFiniteOrder_holds ArtinAllFieldsProofs.P3_11.balancedOfPadicAvatars_holds p ι 𝔫.fld _ ρ (o.isRep 𝔫 h fx)
    (fun V st => or_iff_not_imp_left.2 (irr_aux j.toRingHom ((map_ne_zero_iff j inj).2 ne) sp (Set.forall_mem_range.2 fun g => ?_))) _ ?_
  · rw [← o.rep_toGaloisRat_eq_map h 𝔫 fx]; exact st _ ((mem_G 𝔫).1 g.2)
  have i : Function.Injective (RatioDeterminant.pr 𝔫) := fun a b e => (RatioDeterminant.pl_pr_eq_self 𝔫 a 0).symm.trans ((congrArg (𝔫.pl · 0) e).trans (RatioDeterminant.pl_pr_eq_self 𝔫 b 0))
  filter_upwards [i.tendsto_cofinite.eventually S.primes.eventually_cofinite_notMem] with v hv
  obtain ⟨P, rfl⟩ := RatioDeterminant.un_surjective 𝔫 v
  have n : Place.ofQ p P ∉ Gal.wildLev F := fun m => hv (by rw [RatioDeterminant.proj_unitOfPlace_eq_prime]; exact S.prime_mem_primes.2 (S.isLevel.2 m))
  have fr {g} (f) := o.frob 𝔫 h n (g := g) f ι.toRingHom
  rw [he P _ (RatioDeterminant.proj_unitOfPlace_eq_prime 𝔫 P) hv]
  generalize (r (Gal.frob (RatioDeterminant.pr 𝔫 (RatioDeterminant.un 𝔫 P)))).charpolyRev.map (ι.toRingHom.comp j.toRingHom) = Q at fr
  obtain ⟨A, c, e⟩ := GaloisLifts.Classicality₂.BalancedEigensystem.exists_roots (RatioDeterminant.un 𝔫 P) fun i : Fin (N + 1) => heckeEigenvalue₂ (RatioDeterminant.un 𝔫 P) Q (i + 1)
  refine ⟨P.ideal, A, P.isMaximal, fun m => n ?_, rfl, fun f hf => ?_, ?_⟩
  · exact (RatioDeterminant.char_ofQ P).trans (congrArg _ ((Nat.prime_dvd_prime_iff_eq P.char_prime Fact.out).1 ((P.natCast_mem_iff p).1 m)))
  · have := ((GaloisLifts.Classicality₂.BalancedEigensystem.isPoly_hecke (v := RatioDeterminant.un 𝔫 P) c).iff (e' := fun i => heckeEigenvalue₂ (RatioDeterminant.un 𝔫 P) Q (i + 1)) (Q' := (ρ f⁻¹).val.charpoly.map ι.toRingHom)
      ⟨⟨by simp, (Matrix.charpoly_monic _).map _⟩, fun i => by
        rw [heckeEigenvalue₂, mul_div_cancel₀ _ (by simp [Ideal.absNorm_eq_zero_iff, (RatioDeterminant.un 𝔫 P).ne_bot]), ← fr (g := f⁻¹) (by rwa [inv_inv]), coeff_map, coeff_map,
          ← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, revAt_le (by omega), Nat.add_sub_add_right]⟩).2 fun i => (e i).symm
    ext; simp [this]
  · rintro (_ | j) m
    · simp at m
    · exact e ⟨j, (Finset.mem_Icc.1 m).2⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.FixedLevelGaloisRepresentation
