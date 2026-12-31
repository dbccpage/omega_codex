import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Global
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Tower
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Downward
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Upward
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Characters
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Richness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.GaloisRepresentation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.CuspidalityCriterion
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open Topology Sh.PatchedCuspForms ArtinSoluble.CA IsLocalRing
open ArtinSoluble (QPlace Place PComplete)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {Q : F.Lev} {A O : Type}
  [CommRing A] [IsCNL A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℤ_[p] A] {P : Rep p n A}

namespace DescentTheorem₂
instance (priority := high) topRing : IsTopologicalRing (PadicAlgCl p) := NonUnitalSeminormedRing.toIsTopologicalRing
instance (priority := high) unifGroup : IsUniformAddGroup (PadicAlgCl p) := SeminormedAddCommGroup.to_isUniformAddGroup

theorem near {K : Type} [Field K] [NumberField K] {X : Cx.Side p K} {δ : Fin n → _ →* Aˣ} {m T} (low : IsLow X δ m T) (e : A →+* ℂ) {v} (hv : v ∈ T) (i) :
    ∀ᶠ u in 𝓝 1, smooth X δ m e v i u = 1 := by
  filter_upwards [low.near v hv i, ((IsUltrametricDist.isOpen_sphere (0 : AdelicSymplecticBasics.Fv K v) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with u a b
  rw [smooth_apply, a, mem_sphere_zero_iff_norm.1 b]; simp

variable (𝔫 : Sh.Num F) [CharZero A] [Module.Finite ℤ_[p] A] [PComplete p A] (ι : PadicAlgCl p ≃+* ℂ) {j : A →ₐ[ℤ_[p]] PadicAlgCl p}

theorem lv_wildLev_eq_wild : RatioDeterminant.lv 𝔫 (Gal.wildLev F) = Cx.wild p 𝔫.fld := Set.ext <| (RatioDeterminant.un_surjective 𝔫).forall.2 fun _ =>
  (RatioDeterminant.un_mem_level_iff 𝔫 (S := Gal.wildLev F) fun _ m => ⟨p, m⟩).trans (RatioDeterminant.ofQ_wild.trans (RatioDeterminant.un_mem_wild_iff_char_eq 𝔫 Fact.out).symm)

variable (inj : Function.Injective j) (inp : Inputs) (hn : 0 < n)
include inj inp hn

theorem carries (h : IsTuple (Gal.wildLev F) P) (r : Reached P (maximalIdeal A) F) {ρ} (o : FixedLevelGaloisRepresentation.IsTransportedRepresentation j ρ (P.rep F)) :
    Carries ι ρ (fun i => -(i : ℤ)) (smoothWildTrace E (toC ι j) P) 𝔫.fld := by
  obtain ⟨δ, nb⟩ := TupleFiniteness.exists_wild h
  obtain ⟨T, dp, rich⟩ := exists_isDeep_rich 𝔫 j (FixedLevelGaloisRepresentation.norm_le j) inp hn h r nb
  have low := isLow 𝔫 h nb
  rw [lv_wildLev_eq_wild] at low
  obtain ⟨π, _, wt, sat, chr⟩ := (cuspidal_of_rich_classical_balanced ι inj 𝔫 dp (TupleFiniteness.isClassical h dp nb).small rfl
    (funext fun i => MonoidHom.ext fun a => by exact congrArg (δ i) (mapH_toH 𝔫 T a).symm) low rich (FixedLevelGaloisRepresentation.bal 𝔫 ι inj (TupleFiniteness.isIrr h))).2
  refine ⟨𝔫.nf, π, wt, fun v ne => ?_, fun v e w => ?_⟩
  · have no : Place.ofQ p v ∉ Gal.wildLev F := mt RatioDeterminant.ofQ_wild.1 ne
    refine ⟨o.unrAt 𝔫 (isRep h) no, fun g f => ?_⟩
    rw [o.frob 𝔫 (isRep h) no f]
    exact sat (RatioDeterminant.un 𝔫 v) (mt (RatioDeterminant.un_mem_wild_iff_char_eq 𝔫 Fact.out).1 ne)
  · have m := (RatioDeterminant.un_mem_wild_iff_char_eq 𝔫 Fact.out).2 e
    exact (tr_of_hasChr (near low _ m) (chr _ m) w).trans ((sum_mu 𝔫 (toC ι j) h nb (ι.injective.comp inj) (RatioDeterminant.ofQ_wild.2 e) w).trans (if_pos e))

theorem exists_cusp (h : IsTuple Q P) {δ : _ → Q.H →* Aˣ} (nb : Numbers δ P) (un : ∀ v ∈ RatioDeterminant.lv 𝔫 Q, Unlinked (chars 𝔫 (toC ι j) δ v)) :
    ∃ π : AutomorphicRepresentationsGL.Cusp 𝔫.fld (Fin (n + 1)), (π.Wt fun _ i => -(i : ℤ)) ∧ (∀ v ∉ RatioDeterminant.lv 𝔫 Q, Sat (π.loc v) ((P.rep F (Gal.frob (RatioDeterminant.pr 𝔫 v))).charpolyRev.map (toC ι j))) ∧
      ∀ v ∈ RatioDeterminant.lv 𝔫 Q, HasChr (π.loc v).π (chars 𝔫 (toC ι j) δ v) := by
  have := (RatioDeterminant.sd 𝔫).totallyComplex
  obtain ⟨ρ, o⟩ := FixedLevelGaloisRepresentation.exists_of j (P.rep F)
  have k {L} : (∃ F' ≤ F, ∃ 𝔫' : Sh.Num F', 𝔫'.fld = L ∧ Reached P (maximalIdeal A) F') → Carries ι ρ (fun i => -(i : ℤ)) (smoothWildTrace E (toC ι j) P) L := by
    rintro ⟨F', le, 𝔫', rfl, r⟩
    have h' := h.clean le r.choose_spec.1
    exact carries 𝔫' ι inj inp hn h' r fun g m => by rw [o g (le m), h.rep_apply, h'.rep_apply]
  obtain ⟨⟨S₁, t₁⟩, t₂⟩ := towers 𝔫 h
  obtain ⟨S₀, hS⟩ := (Q.isLevel.1.finite.preimage (f := fun l : ℕ => Filter.Germ.const l) fun _ _ _ _ => Filter.Germ.const_inj.1).exists_finset
  obtain ⟨π, wt, sat, tr⟩ := descend (o.isRep 𝔫 (isRep h) h.fixed) ⟨S₀, fun v no => o.unrAt 𝔫 (isRep h) fun m => no ((hS _).2 ⟨_, m, RatioDeterminant.char_ofQ v⟩)⟩
    (show Towers 𝔫.fld (Carries ι ρ (fun i => -(i : ℤ)) (smoothWildTrace E (toC ι j) P)) from
      ⟨⟨S₁, fun T T' a b => let ⟨m, t, a, b, c⟩ := t₁ T T' a b; ⟨m, t, a, b, k c⟩⟩, fun v w a => let ⟨m, t, a, b, c⟩ := t₂ v w a; ⟨m, t, a, b, k c⟩⟩)
  refine ⟨π, wt, (RatioDeterminant.un_surjective 𝔫).forall.2 fun v no => ?_, (RatioDeterminant.un_surjective 𝔫).forall.2 fun v m => ?_⟩
  · rw [RatioDeterminant.un_mem_level_iff 𝔫 h.fixed] at no
    obtain ⟨g, -, f⟩ := Top.Const.exists_frob 𝔫.eq v
    rw [← o.frob 𝔫 (isRep h) no f]
    exact sat v (fun e => no (Q.isLevel.2 (RatioDeterminant.ofQ_wild.2 e))) (o.unrAt 𝔫 (isRep h) no) g f
  · refine hasChr_of_tr (P := v) (near (isLow 𝔫 h nb) _ m) (un _ m) fun w d => (tr v w d).trans
      (.trans (if_congr .rfl rfl ?_) (sum_mu 𝔫 (toC ι j) h nb (ι.injective.comp inj) ((RatioDeterminant.un_mem_level_iff 𝔫 h.fixed).1 m) w).symm)
    rw [o _ (FixedLevelGaloisRepresentation.mem 𝔫 (ArtinSoluble.Z.PadicHeckeCharacter.mem_grp w)), h.rep_apply]
    exact congrArg ι (AddMonoidHom.map_trace j.toRingHom _).symm
end DescentTheorem₂

variable {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} {𝔫 : Sh.Num F} (𝔬 : FieldChoices 𝔨 𝔫) [CommRing O] [IsCNL O] [PComplete p O] [Algebra ℤ_[p] O] [Algebra (Witt p) O] [Ints p O] [Fits p O]

theorem exists_eig (h : IsTuple Q P) (inp : Inputs) (hn : 0 < n) (f : A →+* O) {δ : _ → Q.H →* Oˣ} (nb : Numbers δ (P.map f))
    (irr : ∀ w ∈ tames Q, ∀ i k, i ≠ k → ∃ g : F.G, ↑g ∈ w.D ∧ (δ i (Q.loc w g)).1 ≠ algebraMap ℤ_[p] O (F.ε g) * δ k (Q.loc w g)) :
    ∃ θ, 𝔬.patchedTheta.IsEig δ ((P.map f).rep F) θ := by
  obtain ⟨R, _, _, _, _, _, a, g, δ, _, ig, rfl, h', nb', rfl⟩ := exists_finite h f nb
  replace h := h'; replace nb := nb'
  rw [show P.map (g.comp a) = (P.map a).map g from rfl]
  generalize P.map a = P at h nb
  rw [TupleFiniteness.rep_map h.toIsRep]
  have := h.finite; have := ((Ints.e (p := p)).comp g).charZero; have := (RatioDeterminant.sd 𝔫).totallyComplex
  have : PComplete p R := .of_mem (maximalIdeal R) fun u => PComplete.mem_maximalIdeal p O (by simpa using u.map g)
  obtain ⟨ι, j, inj⟩ := FixedLevelGaloisRepresentation.exists_emb p R
  obtain ⟨π, wt, sat, chr⟩ := DescentTheorem₂.exists_cusp 𝔫 ι inj inp hn h nb (unlinked 𝔫 _ h nb (ι.injective.comp inj) fun w m i k ne =>
    (irr w m i k ne).imp fun x => And.imp_right <| mt fun e => (congrArg g e).trans (by rw [map_mul, DescentTheorem₂.map_padic]; rfl))
  have low := isLow 𝔫 h nb
  obtain ⟨T, hT⟩ := low.lev.1.exists_finset_coe
  rw [← hT] at low sat chr
  obtain ⟨D, fo, k, le, occ⟩ := low.occurs ι inj wt sat chr
  rw [show Cx.deg 𝔫.fld = F.d from 𝔫.deg_eq] at le
  refine exists_theta 𝔬 h.fixed g ig (small h nb) hT fo (fun v fx => ?_) le occ
  obtain ⟨u, rfl⟩ := RatioDeterminant.exists_eq_pr_of_isFixed 𝔫 fx
  rw [RatioDeterminant.pl_pr_eq_self]

end ArtinAllFields.EF.MC.TupleDescent
