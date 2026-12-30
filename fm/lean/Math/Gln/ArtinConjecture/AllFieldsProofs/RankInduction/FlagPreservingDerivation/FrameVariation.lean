import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.FlagPreservingDerivation.DualNumbers
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FlaggedDualDerivations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt

theorem isLocalHom_of_surj {R B H : Type} [CommRing R] [IsLocalRing R] [CommRing B] [Nontrivial B] [FunLike H R B]
    [RingHomClass H R B] (f : H) (hf : Function.Surjective f) : IsLocalHom f := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  obtain ⟨c, hc⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := hf c
  have h1 : f (1 - a * b) = 0 := by rw [map_sub, map_one, map_mul, hc, sub_self]
  have hu : IsUnit (1 - a * b) :=
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (a * b)).resolve_left fun u => hna (isUnit_of_mul_isUnit_left u)
  have := hu.map f
  rw [h1] at this
  exact not_isUnit_zero this

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}

theorem isSol_of_le {R : Type} [CommRing R] [Algebra O R] [IsLocalRing R] (f : 𝒰 O F n →ₐ[O] R) [IsLocalHom f]
    (h : sols O n S ≤ RingHom.ker f) : IsSol S ((uS O F n).map f) :=
  (Rep.problem_sol n S O).of_le f (by rw [← Rep.sols_def]; exact h)

section move
variable {R : Type} [CommRing R]

noncomputable def moveSol (P : Sol F n R) (h hi : WildPrime F → El n R) : Sol F n R :=
  { P with c := fun v g => groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v g)) (h v), j := fun v => groupLaw₂ P.t (P.j v) (h v) }

theorem groupMul_cancel_left_of_eq_one (t : Fin n → R) {h hi : El n R} (e : groupLaw₂ t h hi = 1) (x : El n R) : groupLaw₂ t h (groupLaw₂ t hi x) = x := by
  rw [← groupMul_assoc, e, one_groupMul]

theorem isSol_move {P : Sol F n R} (hP : IsSol S P) {h hi : WildPrime F → El n R}
    (e₁ : ∀ v, groupLaw₂ P.t (hi v) (h v) = 1) (e₂ : ∀ v, groupLaw₂ P.t (h v) (hi v) = 1)
    (cont : ∀ v (a : ElementCoordinate n), ArtinSoluble.IsCont R fun g : Dec v.1 => a.val (groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v g)) (h v))) :
    IsSol S (moveSol P h hi) where
  chr := hP.chr
  comp v := {
    one := by
      show groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v 1)) (h v) = 1
      rw [(hP.comp v).one, groupMul_one, e₁]
    mul := fun g g' => by
      show groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v (g * g'))) (h v) =
        groupLaw₂ P.t (groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v g)) (h v)) (groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v g')) (h v))
      rw [(hP.comp v).mul]
      simp only [groupMul_assoc, groupMul_cancel_left_of_eq_one P.t (e₂ v)]
    cont := cont v }
  tors v g m := by
    obtain ⟨d1, a1⟩ := hP.tors v g m
    refine ⟨?_, fun j => ?_⟩
    · show (toMat P.t (groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v g)) (h v)).y).det = 1
      have := congrArg (fun x : El n R => (toMat P.t x.y).det) (e₁ v)
      simp only [groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.det_mul, El.one_y, toMat_one, Matrix.det_one] at this ⊢
      rw [d1]; linear_combination this
    · show (groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v g)) (h v)).a P.t j = 1
      have := congrArg (fun x : El n R => x.a P.t j) (e₁ v)
      simp only [a_groupMul, a_one] at this ⊢
      rw [a1 j]; linear_combination this
  rep := hP.rep
  unr := hP.unr
  chart := hP.chart
  η_zero := hP.η_zero
  frame v g := by
    show groupLaw₂ P.t (P.x g) (groupLaw₂ P.t (P.j v) (h v)) =
      groupLaw₂ P.t (groupLaw₂ P.t (P.j v) (h v)) (groupLaw₂ P.t (groupLaw₂ P.t (hi v) (P.c v g)) (h v))
    rw [← groupMul_assoc P.t (P.x g), hP.frame v g]
    simp only [groupMul_assoc, groupMul_cancel_left_of_eq_one P.t (e₂ v)]

set_option maxHeartbeats 1000000 in
theorem isCont_conj {G : Type} [TopologicalSpace G] (t : Fin n → R) (l r : El n R) (x : G → El n R)
    (hx : ∀ e : ElementCoordinate n, ArtinSoluble.IsCont R fun g => e.val (x g)) (e : ElementCoordinate n) :
    ArtinSoluble.IsCont R fun g => e.val (groupLaw₂ t (groupLaw₂ t l (x g)) r) := by
  classical
  let C : R →+* MvPolynomial (ElementCoordinate n) R := MvPolynomial.C
  let U : El n (MvPolynomial (ElementCoordinate n) R) := ElementCoordinate.of fun a => MvPolynomial.X a
  have key : ∀ g, e.val (groupLaw₂ t (groupLaw₂ t l (x g)) r) =
      MvPolynomial.eval (fun a => a.val (x g)) (e.val (groupLaw₂ (C ∘ t) (groupLaw₂ (C ∘ t) (l.map C) U) (r.map C))) := by
    intro g
    set φ : MvPolynomial (ElementCoordinate n) R →+* R := MvPolynomial.eval fun a => a.val (x g)
    rw [← Rep.val_map φ, map_groupMul, map_groupMul]
    have h1 : (φ : _ → R) ∘ (C ∘ t) = t := funext fun j => by simp [φ, C]
    have h2 : ∀ z : El n R, (z.map C).map φ = z := fun z => by
      rw [← Rep.of_val ((z.map C).map φ)]
      conv_rhs => rw [← Rep.of_val z]
      congr 1; funext a; simp [Rep.val_map, φ, C]
    have h3 : U.map φ = x g := by
      rw [← Rep.of_val (U.map φ)]
      conv_rhs => rw [← Rep.of_val (x g)]
      congr 1; funext a; simp [Rep.val_map, Rep.val_of, U, φ]
    rw [h1, h2, h2, h3]
  simp only [key]
  exact isCont_eval (T := G) (fun (a : ElementCoordinate n) g => a.val (x g)) hx _

theorem moveSol_map {R' : Type} [CommRing R'] (P : Sol F n R) (h hi : WildPrime F → El n R) (f : R →+* R') :
    (moveSol P h hi).map f = moveSol (P.map f) (fun v => (h v).map f) (fun v => (hi v).map f) := by
  simp only [moveSol, Sol.map, Loc.map, map_groupMul]

theorem moveSol_one (P : Sol F n R) : moveSol P (fun _ => 1) (fun _ => 1) = P := by
  simp only [moveSol, one_groupMul, groupMul_one]
end move

section tan
variable {𝔭 : Ideal (𝒰 O F n)} [𝔭.IsPrime]


set_option maxHeartbeats 2000000 in
theorem exists_move (hs : sols O n S ≤ 𝔭) (X : WildPrime F → Gal.Mat n (𝒰 O F n ⧸ 𝔭)) :
    ∃ D ∈ Tan (Ideal.Quotient.mkₐ O 𝔭) (sols O n S), (∀ r, D (data O F n r) = 0) ∧ (∀ j, D ((uS O F n).t j) = 0) ∧
      ∀ v g i k, D (((uS O F n).c v g).y i k) =
        (triangularAlgebraMul (Ideal.Quotient.mk 𝔭 ∘ (uS O F n).t) (((uS O F n).c v g).y.map (Ideal.Quotient.mk 𝔭)) (X v) -
         triangularAlgebraMul (Ideal.Quotient.mk 𝔭 ∘ (uS O F n).t) (X v) (((uS O F n).c v g).y.map (Ideal.Quotient.mk 𝔭))) i k := by
  classical
  set P := uS O F n with hPdef
  set π : 𝒰 O F n →ₐ[O] (𝒰 O F n ⧸ sols O n S) := Ideal.Quotient.mkₐ O (sols O n S) with hπdef
  set κ : (𝒰 O F n ⧸ sols O n S) →ₐ[O] 𝒰 O F n ⧸ 𝔭 := Ideal.Quotient.factorₐ O hs with hκdef
  have hκπ : ∀ r, κ (π r) = Ideal.Quotient.mk 𝔭 r := fun r => rfl
  have hκs : Function.Surjective κ := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨π a, rfl⟩
  choose Xb hXb using fun (v : WildPrime F) (i k : Fin (n + 1)) => hκs (X v i k)
  set Xm : WildPrime F → Gal.Mat n (𝒰 O F n ⧸ sols O n S) := fun v => Matrix.of (Xb v) with hXm
  haveI : IsLocalHom π := isLocalHom_of_surj π Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (algebraMap O (𝒰 O F n)) := (inferInstance : AnalyticLocalRing O (𝒰 O F n)).loc
  haveI hOB : IsLocalHom (algebraMap O (𝒰 O F n ⧸ sols O n S)) := ⟨fun a ha => by
    have e : algebraMap O (𝒰 O F n ⧸ sols O n S) a = π (algebraMap O (𝒰 O F n) a) := (π.commutes a).symm
    rw [e] at ha
    exact isUnit_of_map_unit (algebraMap O (𝒰 O F n)) a (isUnit_of_map_unit π _ ha)⟩
  haveI : IsCNL (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) := isCompleteNoetherianLocal_trivSqZeroExt (𝒰 O F n ⧸ sols O n S)
  haveI hOR : IsLocalHom (algebraMap O (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S))) := ⟨fun a ha => by
    have h1 := TrivSqZeroExt.isUnit_iff_isUnit_fst.1 ha
    have h2 : (algebraMap O (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) a).fst = algebraMap O (𝒰 O F n ⧸ sols O n S) a := by simp [Algebra.algebraMap_eq_smul_one]
    rw [h2] at h1
    exact isUnit_of_map_unit (algebraMap O (𝒰 O F n ⧸ sols O n S)) a h1⟩
  set f₀ : 𝒰 O F n →ₐ[O] (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) := (TrivSqZeroExt.inlAlgHom O (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)).comp π with hf₀
  haveI : IsLocalHom f₀ := ⟨fun a ha => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at ha
    exact isUnit_of_map_unit π a ha⟩
  have hP₀ : IsSol S (P.map f₀) := isSol_of_le f₀ fun r hr => by
    rw [RingHom.mem_ker]
    have : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hr
    show TrivSqZeroExt.inl (π r) = 0
    rw [this, TrivSqZeroExt.inl_zero]
  set P₀ := P.map f₀ with hP₀def
  set t₀ := P₀.t with ht₀def
  have ht₀ : t₀ = fun j => inl (π (P.t j)) := rfl
  set fstR : (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) →+* (𝒰 O F n ⧸ sols O n S) := (TrivSqZeroExt.fstHom O (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)).toRingHom with hfstR
  set hv : WildPrime F → El n (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) := fun v => ⟨1 + (Xm v).map inr, 0⟩ with hhv
  have hv_fst : ∀ v, (hv v).map fstR = 1 := fun v => by
    refine El.ext ?_ (funext fun j => ?_)
    · ext i k
      simp only [hhv, El.map, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, El.one_y]
      split_ifs <;> simp [fstR]
    · simp [hhv, El.map, fstR]
  have hu : ∀ v, IsUnit (TriangularMonoid.of t₀ (hv v)) := fun v => by
    rw [TriangularMonoid.isUnit_iff]
    refine ⟨?_, fun j => ?_⟩
    · rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      have h1 := fstR.map_det (toMat t₀ (hv v).y)
      have e : fstR.mapMatrix (toMat t₀ (hv v).y) = 1 := by
        rw [RingHom.mapMatrix_apply, map_toMat]
        have : (hv v).y.map fstR = 1 := congrArg El.y (hv_fst v)
        rw [this, toMat_one]
      rw [e, Matrix.det_one] at h1
      show IsUnit (fstR (toMat t₀ (hv v).y).det); rw [h1]; exact isUnit_one
    · rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      show IsUnit (fstR ((hv v).a t₀ j))
      rw [Rep.map_a, hv_fst, a_one]; exact isUnit_one
  set hiv : WildPrime F → El n (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) := fun v => ((hu v).unit⁻¹ : (TriangularMonoid t₀)ˣ).val with hhiv
  have e₁ : ∀ v, groupLaw₂ t₀ (hiv v) (hv v) = 1 := fun v => by
    have := (hu v).unit.inv_mul; rw [IsUnit.unit_spec] at this; exact this
  have e₂ : ∀ v, groupLaw₂ t₀ (hv v) (hiv v) = 1 := fun v => by
    have := (hu v).unit.mul_inv; rw [IsUnit.unit_spec] at this; exact this
  have hiv_fst : ∀ v, (hiv v).map fstR = 1 := fun v => by
    have := congrArg (El.map fstR) (e₁ v)
    rw [map_groupMul, hv_fst, groupMul_one, El.map_one] at this
    exact this
  set P₁ := moveSol P₀ hv hiv with hP₁def
  have hP₁ : IsSol S P₁ := isSol_move hP₀ e₁ e₂ fun v a =>
    isCont_conj t₀ (hiv v) (hv v) (P₀.c v) (hP₀.comp v).cont a
  have hP₁fst : P₁.map fstR = P.map π := by
    rw [hP₁def, moveSol_map]
    have a1 : (fun v => (hv v).map fstR) = fun _ => (1 : El n (𝒰 O F n ⧸ sols O n S)) := funext hv_fst
    have a2 : (fun v => (hiv v).map fstR) = fun _ => (1 : El n (𝒰 O F n ⧸ sols O n S)) := funext hiv_fst
    rw [a1, a2, moveSol_one]
    rfl
  have hco : ∀ a, (P₁.co a).fst = π (P.co a) := fun a => by
    have := Rep.sol_co_map fstR P₁ a
    rw [hP₁fst, Rep.sol_co_map π] at this
    exact this.symm
  haveI : IsLocalRing (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) := trivSqZeroExt_isLocalRing₂
  have hmax : ∀ a, P₁.co a ∈ maximalIdeal (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) := fun a => by
    rw [trivSqZeroExt_mem_maximalIdeal_iff, hco a]
    refine (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun u => ?_)
    exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 (Rep.universalSolution_coord_mem_maximalIdeal a)) (isUnit_of_map_unit π _ u)
  set Ψ : 𝒰 O F n →ₐ[O] (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) := P₁.hom O with hΨdef
  have hΨX : ∀ i, Ψ (Ser.X O i) = P₁.co i := fun i => Ser.ev_X hmax i
  haveI : IsLocalHom Ψ := (Ser.isLocalHom_iff Ψ).2 fun i => by rw [hΨX]; exact hmax i
  have hΨmap : P.map Ψ = P₁ := Sol.map_hom hmax
  have hker : sols O n S ≤ RingHom.ker Ψ := (sols_le_ker Ψ).2 (by rw [hΨmap]; exact hP₁)
  have hfstΨ : ∀ r, (Ψ r).fst = π r := by
    haveI hloc : IsLocalHom ((TrivSqZeroExt.fstHom O (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)).comp Ψ) := ⟨fun a ha =>
      isUnit_of_map_unit Ψ a ((TrivSqZeroExt.isUnit_iff_isUnit_fst).2 ha)⟩
    have := Ser.hom_ext ((TrivSqZeroExt.fstHom O (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)).comp Ψ) π fun i => by
      show (Ψ (Ser.X O i)).fst = π (Ser.X O i)
      rw [hΨX, hco, hPdef, uS, Rep.sol_co_of]
    exact fun r => congrArg (fun φ => φ r) this
  let D : 𝒰 O F n →ₗ[O] 𝒰 O F n ⧸ 𝔭 :=
    { toFun := fun r => κ (Ψ r).snd
      map_add' := fun a b => by simp
      map_smul' := fun c r => by simp }
  have hD : ∀ r, D r = κ (Ψ r).snd := fun r => rfl
  refine ⟨D, ⟨fun a b => ?_, fun a ha => ?_⟩, fun r => ?_, fun j => ?_, fun v g i k => ?_⟩
  · rw [hD, hD, hD, map_mul, snd_mul', hfstΨ, hfstΨ, map_add, map_mul, map_mul, hκπ, hκπ]
    simp only [Ideal.Quotient.mkₐ_eq_mk]; ring
  · rw [hD, RingHom.mem_ker.1 (hker ha)]; simp
  ·
    haveI hloc1 : IsLocalHom (Ψ.comp (data O F n)) := Rep.local_comp Ψ (data O F n)
    haveI hloc2 : IsLocalHom (f₀.comp (data O F n)) := Rep.local_comp f₀ (data O F n)
    have hdX : ∀ i, data O F n (Ser.X O i) = P.dat.co i := fun i => Ser.ev_X (Rep.dat_mem Rep.universalSolution_coord_mem_maximalIdeal) i
    have eΨ : (P.map Ψ).dat = P.dat.map Ψ := by
      have := Sol.dat_map P Ψ.toRingHom; simpa using this
    have ef : (P.map f₀).dat = P.dat.map f₀ := by
      have := Sol.dat_map P f₀.toRingHom; simpa using this
    have := Ser.hom_ext (Ψ.comp (data O F n)) (f₀.comp (data O F n)) fun i => by
      show Ψ (data O F n (Ser.X O i)) = f₀ (data O F n (Ser.X O i))
      rw [hdX, ← Rep.dat_co_map Ψ, ← Rep.dat_co_map f₀, ← eΨ, ← ef, hΨmap]
      rfl
    have e := congrArg (fun φ => φ r) this
    simp only [AlgHom.comp_apply] at e
    rw [hD, e]
    show κ (inl (π _) : (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S))).snd = 0
    simp
  · have : Ψ (P.t j) = f₀ (P.t j) := by
      show (P.map Ψ).t j = P₀.t j
      rw [hΨmap]; rfl
    rw [hD, this]
    show κ (inl (π _) : (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S))).snd = 0
    simp
  ·
    have e1 : Ψ ((P.c v g).y i k) = (P₁.c v g).y i k := by
      show ((P.map Ψ).c v g).y i k = _
      rw [hΨmap]
    rw [hD, e1]
    have yc : (P₁.c v g).y = triangularAlgebraMul t₀ (triangularAlgebraMul t₀ (hiv v).y ((P.c v g).y.map f₀)) (hv v).y := rfl
    have hfy : ∀ z : El n (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)), z.y.map fst = (z.map fstR).y := fun z => rfl
    have hiy_fst : (hiv v).y.map fst = 1 := by rw [hfy, hiv_fst]; rfl
    have hy_fst : (hv v).y.map fst = 1 := by rw [hfy, hv_fst]; rfl
    have hy_snd : (hv v).y.map snd = Xm v := by
      ext a b
      simp only [hhv, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr]
      split_ifs <;> simp
    have hc_fst : ((P.c v g).y.map f₀).map fst = (P.c v g).y.map π := by ext; rfl
    have hc_snd : ((P.c v g).y.map f₀).map snd = 0 := by ext; rfl
    have hiy_snd : (hiv v).y.map snd = -Xm v := by
      have := congrArg (fun z : El n (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S)) => z.y.map snd) (e₁ v)
      simp only [groupMul_y_eq_algebraMul, ht₀] at this
      rw [omul_map_snd, hiy_fst, hy_snd, hy_fst, orderMul_one, one_orderMul] at this
      have h0 : (1 : El n (TrivSqZeroExt (𝒰 O F n ⧸ sols O n S) (𝒰 O F n ⧸ sols O n S))).y.map snd = 0 := by
        ext a b; simp only [El.one_y, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [h0] at this
      exact eq_neg_of_add_eq_zero_right this
    have key : (P₁.c v g).y.map snd =
        triangularAlgebraMul (fun j => π (P.t j)) ((P.c v g).y.map π) (Xm v) - triangularAlgebraMul (fun j => π (P.t j)) (Xm v) ((P.c v g).y.map π) := by
      rw [yc, ht₀, omul_map_snd, omul_map_fst, omul_map_snd, hiy_fst, hiy_snd, hy_fst, hy_snd, hc_fst, hc_snd]
      simp only [one_orderMul, orderMul_one, orderMul_zero, zero_add]
      ext a b; simp [orderMul_apply, Finset.sum_neg_distrib, sub_eq_add_neg, mul_neg, neg_mul]
    have := congrFun₂ key i k
    simp only [Matrix.map_apply] at this
    rw [this]
    set κ' : (𝒰 O F n ⧸ sols O n S) →+* 𝒰 O F n ⧸ 𝔭 := κ.toRingHom
    have hX : X v = (Xm v).map κ' := by ext a b; exact (hXb v a b).symm
    have hc' : (P.c v g).y.map (Ideal.Quotient.mk 𝔭) = ((P.c v g).y.map π).map κ' := rfl
    have ht' : (Ideal.Quotient.mk 𝔭 ∘ P.t) = κ' ∘ (fun j => π (P.t j)) := rfl
    rw [hX, hc', ht', ← map_orderMul, ← map_orderMul]
    simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]
    rfl
end tan

end ArtinAllFieldsProofs.FlaggedDualDerivations
