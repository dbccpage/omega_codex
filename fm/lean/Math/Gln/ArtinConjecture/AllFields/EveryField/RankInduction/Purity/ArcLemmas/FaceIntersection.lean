import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.CrossingDeformation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.ProductFactor
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.FiniteModels
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.RegularAtPurePoint
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}
namespace ArcCohomologyAlgebra
open ParallelLoci
open Finsupp renaming linearCombination → lc

section
open Ex.OrdinaryComplexParts
variable {O : Type} {Ω : Type*} [CommRing O] [IsCNL O] [Monoid Ω] {𝔐 : Submonoid Ω} {θ : Ω → O} {X : OrdinaryComplexParts O Ω} {z : Ω →₀ O}

theorem map_residue : ResidueField.map (residue O) = residue _ := RingHom.ext (residue_surjective.forall.2 fun _ => rfl)

theorem absent (ch : IsCh 𝔐 θ) (fin : X.IsFin) (un : Unital 𝔐 θ z) (h : ∀ j, HomologicalComplex.homologyMap (X.act z) j = 0) :
    (X.bc (residue O)).Absent 𝔐 (residue O ∘ θ) := by
  obtain ⟨e, ue, pr⟩ := exists_prim (fun _ : Unit => X) (fun _ => fin) ch.one ch.mul
  obtain ⟨⟨m, su⟩, b, bd⟩ := And.intro (prim_surj (pr ())) fin.bd
  have o : m.π = 0 := by
    ext i x
    exact above m b bd (fun j _ c => (su z un j c).elim fun x e => by rw [← e, H_null.1 (h j), map_zero]) i (sub_one_lt i) _
  exact ⟨_, ue.map _, fun j => by rw [← (m.part_homotopic_baseChange (residue O)).2.some.homologyMap_eq, o, Functor.map_zero, Limits.zero_comp, HomologicalComplex.homologyMap_zero]⟩

omit [IsCNL O] in
theorem line_of {Y : ArtinAllFields.OperatorCalculus.Cx O} {op : Ω → (Y ⟶ Y)} {j} (e : X = ⟨Y, op⟩) (h : ∃ c : Vec Y j, c.IsProj (lc O op z) ∧ ∀ T, c.val (op T) = θ T) : ∃ c : Vec X.X j, c.IsProj (X.act z) := by
  subst e; exact h.imp fun _ h => h.1

def Three (π : O →+* B) (X : OrdinaryComplexParts O Ω) (Y : OrdinaryComplexParts B Ω) (K : OrdinaryComplexParts (ResidueField O) Ω) : Prop := X.IsFin ∧ (X.bc π).Eqv Y ∧ (X.bc (residue O)).Eqv K

theorem core' [IsLocalRing B] (ch : IsCh 𝔐 θ) {π : O →+* B} {w u j J k} (reg : IsSMulRegular O w) (su : Surjective π) (ker : RingHom.ker π = .span {w}) {X : Test → OrdinaryComplexParts R Ω} {γ : R →+* O}
    (fX : ∀ t, ((X t).bc γ).IsFin) (f₀ : ((X .ord).bc (π.comp γ)).IsFin) {C₀ C₁ C₂ F₁ F₂ : OrdinaryComplexParts O Ω} {D₀ D₁ D₂ K₀ K₁ K₂ F'} (h₀ : Three π C₀ D₀ K₀) (h₁ : Three π C₁ D₁ K₁) (h₂ : Three π C₂ D₂ K₂)
    (cr : Crossing ((X .ord).bc (π.comp γ)) D₀ 𝔐 (π ∘ θ) j J (π u) k) (tX : InductionComplexes.Tri ((X .ord).bc (π.comp γ)).op ((X .crit).bc (π.comp γ)).op ((X .comp).bc (π.comp γ)).op)
    (tC : InductionComplexes.Tri D₀.op D₁.op D₂.op) (tK : InductionComplexes.Tri K₀.op K₁.op K₂.op) (t' : InductionComplexes.Tri (OrdinaryComplexParts.op F') ((X .comp).bc ((residue O).comp γ)).op K₂.op) (t : InductionComplexes.Tri F₁.op ((X .crit).bc γ).op C₁.op)
    (aF : (F₂.bc (residue O)).Absent 𝔐 (residue O ∘ θ)) (fF : F₂.IsFin) (eF : (F₂.bc (residue O)).Eqv F') (aC : K₂.Absent 𝔐 (residue O ∘ θ))
    (nil : ∃ m : ℕ, ∀ x : F₁.X.homology j, u ^ m • x = 0) {z} (uz : Unital 𝔐 (residue O ∘ θ) z) (line : ∃ c : Vec K₀.X j, c.IsProj (K₀.act z)) :
    ∃ (e : _) (val : Ω → O) (q : Ideal O), q.IsPrime ∧ w ∉ q ∧ Unital 𝔐 θ e ∧ (∀ T ∈ 𝔐, residue O (val T) = residue O (θ T)) ∧
      (∀ z, HomologicalComplex.homologyMap (F₁.act z) j = 0 → lc O val z ∈ q) ∧ ∀ {R : Type} [CommRing R] (f : O →+* R) Y, q ≤ RingHom.ker f → (C₁.bc f).Eqv Y →
        ∃ c : Vec Y.X j, c.IsProj (Y.act (emap f e)) ∧ ∀ T, c.val (Y.op T) = f (val T) :=
  core ch (F := fun | .crit => F₁ | _ => F₂) (C := fun | .ord => C₀ | .crit => C₁ | .comp => C₂) fX (fun | .ord => h₀.1 | .crit => h₁.1 | .comp => h₂.1) fF reg su ker f₀ (baseChange_baseChange₂ ..) h₀.2.1 h₀.2.2 cr
    (tX.congr .refl (baseChange_baseChange₂ ..).symm (baseChange_baseChange₂ ..).symm) (tC.congr .refl h₁.2.1.symm h₂.2.1.symm) (tK.congr .refl h₁.2.2.symm h₂.2.2.symm) (t'.congr eF.symm (baseChange_baseChange₂ ..).symm h₂.2.2.symm) t aF
    (aC.eqv h₂.2.2.symm) nil ⟨z, uz, line⟩
end

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Frame.cxR ordinaryFaceComplex
variable {𝔞 : LevelAlphabet 𝔱 S} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {h : C.c + b + D.N ≤ n + 1} (σ : Site ν C h 𝔞 𝔶 𝔦)

structure Meet (𝔞' : LevelAlphabet 𝔱 S) (t : Test) (τ : (𝔱.fr n S).Tower 𝔱.𝔫) where
  R : Type
  [ring : CommRing R] [cnl : IsCNL R] [dom : IsDomain R]
  q : σ.O →+* R
  [loc : IsLocalHom q]
  G : 𝕋 (OO W) D.K n →+* R
  val : (𝔱.fr n S).Ops 𝔱.𝔫 → σ.O
  surj : Surjective q
  deforms : 𝔞.Deforms 𝔶 (C.c + b) τ ((ResidueField.map q).comp σ.s) G (q ∘ val)
  cuts : 𝔞.Cuts τ G (q ∘ val)
  ov : (q.comp (σ.γ.comp σ.f)).comp ν.oo = G.comp (𝔱.fr n S).ι
  ker : t.ideal W n (C.c + b) S ≤ RingHom.ker G
  face : ∃ e F, IsFace (C.c + b) ν C t e F ∧ ∀ z : _ →₀ σ.O, (∀ T ∈ z.support, T ∈ (𝔱.fr n S).polys (𝔞'.set n)) →
    (∀ j, HomologicalComplex.homologyMap ((F.bc (σ.γ.comp σ.f)).act z) j = 0) → q (lc σ.O val z) = 0
attribute [instance] Meet.ring Meet.cnl Meet.dom Meet.loc

theorem Meet.ker_s {𝔞' t τ} (m : Meet σ 𝔞' t τ) : RingHom.ker ((ResidueField.map m.q).comp σ.s) = 𝔦 :=
  (RingHom.ker_comp_of_injective _ (ResidueField.map m.q).injective).trans σ.ker_s

theorem fibre_eq (τ : (𝔱.fr n S).Tower 𝔱.𝔫) : (𝔱.fr n S).cxR τ ((((residue σ.O).comp σ.γ).comp σ.f).comp ν.oo) = ⟨_, (𝔱.fr n S).op τ (σ.s.comp (data (OO W) D.K n).toRingHom)⟩ := by
  rw [show (((residue σ.O).comp σ.γ).comp σ.f).comp ν.oo = (σ.s.comp (data (OO W) D.K n).toRingHom).comp (𝔱.fr n S).ι from RingHom.ext σ.ov, Frame.cxR_eq]

variable (E : 𝔞.Edge A 𝔶 b C 𝔦)
include E

theorem char : (p : 𝒰 (OO W) D.K n) ∉ 𝔦 := E.eq ▸ (E.whole.unob.p_mem (E.whole.unob.at_of_std (Branches₂.std_edgeDivisor _ _))).1
theorem unit_p : IsUnit (p : σ.O) := (residue_ne_zero_iff_isUnit _).1 fun z => char E (σ.ker_s.le ((map_natCast σ.s p).trans ((map_natCast _ p).symm.trans z)))
theorem unit : IsUnit (p * σ.γ.comp σ.f (Sh.lim _ ν.y.st.disc)) := (unit_p σ E).mul ((isUnit_of_map_unit (residue σ.B) _ σ.apart.disc).map σ.γ)

theorem exists_meet (ed : 𝔞.AtEdge 𝔶 b C 𝔦) (no : IsEmpty (Meet σ 𝔞 .comp ((𝔱.fr n S).ord 𝔱.𝔫))) (𝔞') : ∃ m : Meet σ 𝔞' .crit (𝔱.crit n (C.c + b) S), m.G (uT _ _ n).w ≠ 0 := by
  have dp := RegularCompressions.deep E.whole.1
  have up {R : Type} [CommRing R] (f : σ.O →+* R) : IsUnit (p : R) := map_natCast f p ▸ (unit_p σ E).map f
  have fx : fixed _ n (C.c + b) S ≤ RingHom.ker (σ.s.comp (data (OO W) D.K n).toRingHom) :=
    fun _ m => σ.ker_s.ge ((nice E).ge ((Branches₂.nice E.whole.unob (Branches₂.std_blk _)).ge (fixed_le m)))
  obtain ⟨θ₀, cu, th₀⟩ : ∃ θ, 𝔞.Cuts ((𝔱.fr n S).ord _) (σ.s.comp (data (OO W) D.K n).toRingHom) θ ∧ 𝔞.IsTheta 𝔶 σ.s θ := by
    obtain ⟨θ, c, t⟩ := ed.line
    obtain ⟨φ, e⟩ := RegularCompressions.exists_gen σ.ker_s
    rw [← e, RingHom.comp_assoc]
    exact ⟨_, RegularCompressions.cuts_map c φ, theta_map t φ⟩
  obtain ⟨e, θ, J, k, a, ma, th, cr⟩ := σ.cross
  obtain ⟨F, X, fa, md⟩ := exists_model ν C dp E.whole.large e E.ours.fits σ.apart
  have eq := theta_eq (A := A) (b := b) (C := C) (by rw [σ.ker_s]; exact E) th th₀
  have lin {z : _ →₀ ResidueField σ.O} (s : ∀ T ∈ z.support, T ∈ (𝔱.fr n S).polys (𝔞.set n)) (ne : lc _ θ₀ z ≠ 0) :
    Unital ((𝔱.fr n S).polys (𝔞.set n)) (residue σ.O ∘ θ) z := ⟨s, .mk0 _ (Eq.trans_ne (Finset.sum_congr rfl fun T m => congrArg (z T * ·) (eq T (s T m))) ne)⟩
  have aF : (((F .comp).bc (σ.γ.comp σ.f)).bc (residue σ.O)).Absent ((𝔱.fr n S).polys (𝔞.set n)) (residue σ.O ∘ θ) := by
    obtain ⟨v, rfl⟩ := residue_surjective.comp_left θ₀
    have : IsCNL (ResidueField σ.O) := {}
    by_contra ab
    refine no.elim ⟨ResidueField σ.O, residue σ.O, _, v, residue_surjective, ⟨fun _ => (RingHom.congr_fun map_residue _).symm, le_sup_left.trans fx, cu.elim fun _ h => h.1.has,
      by rw [map_residue]; exact theta_map th₀ _⟩, cu, RingHom.ext σ.ov, fx, e, _, fa .comp nofun, fun z s o => by_contra fun ne => ab ?_⟩
    exact absent (𝔐 := ((𝔱.fr n S).polys (𝔞.set n)).toSubmonoid) ⟨(eq 1 (Subring.one_mem _)).trans (cu.elim fun _ h => ThetaCoefficients.val_one h.1.has), RegularCompressions.theta_mul E.whole.1 (nice E) σ.ker_s th⟩
      ((fa .comp nofun).fin _ (unit σ E)) ⟨s, isUnit_of_map_unit (residue σ.O) _ (Ex.linearCombination_emap (residue σ.O) θ z ▸
        (lin (z := emap (residue σ.O) z) (fun T m => s T (Finsupp.support_mapRange m)) ((Ex.linearCombination_emap ..).trans_ne ne)).unit)⟩ o
  obtain ⟨z, o, supp⟩ := cu
  have aC : OrdinaryComplexParts.Absent ⟨_, (𝔱.fr n S).op (𝔱.comp n (C.c + b) S) (σ.s.comp (data (OO W) D.K n).toRingHom)⟩ ((𝔱.fr n S).polys (𝔞.set n)) (residue σ.O ∘ θ) := by
    obtain ⟨T, m, ne, z⟩ := RegularCompressions.exists_kill E.whole (nice E) (char E) E.good σ.ker_s th₀
    exact ⟨.single T 1, lin (fun U k => Finset.mem_singleton.1 (Finsupp.support_single_subset k) ▸ m) (by rwa [Finsupp.linearCombination_single, one_smul]), by rw [OrdinaryComplexParts.act_single]; exact z⟩
  have wt {R : Type} [CommRing R] (f : σ.O →+* R) : (𝔱.fr n S).weightIdeal₂ (blk D (C.c + b)) ≤ RingHom.ker (((f.comp σ.γ).comp σ.f).comp ν.oo) := fun _ m => (congrArg f (σ.weightsLeKer m)).trans f.map_zero
  have w0 := σ.ker_π.ge (Ideal.mem_span_singleton_self _)
  have bc (τ : (𝔱.fr n S).Tower 𝔱.𝔫) {R : Type} [CommRing R] (f : σ.O →+* R) :
    (((𝔱.fr n S).cxR τ ((σ.γ.comp σ.f).comp ν.oo)).bc f).Eqv ((𝔱.fr n S).cxR τ (((f.comp σ.γ).comp σ.f).comp ν.oo)) := Frame.cxR_baseChange ..
  have m₀ := md σ.γ (unit_p σ E)
  have := isNoetherianRing_of_surjective _ _ σ.π σ.surj
  have m₁ := md (σ.π.comp σ.γ) (up σ.π)
  have three (τ) (m : τ ∈ [(𝔱.fr n S).ord 𝔱.𝔫, 𝔱.crit n (C.c + b) S, 𝔱.comp n (C.c + b) S]) : Three σ.π ((𝔱.fr n S).cxR τ ((σ.γ.comp σ.f).comp ν.oo))
      ((𝔱.fr n S).cxR τ (((σ.π.comp σ.γ).comp σ.f).comp ν.oo)) ((𝔱.fr n S).cxR τ ((((residue σ.O).comp σ.γ).comp σ.f).comp ν.oo)) :=
    ⟨(𝔱.isFin dp E.whole.fits τ m).elim fun _ h => Frame.isFin_cxR _ dp h _ (unit_p σ E), bc τ _, bc τ _⟩
  have t := m₀.2.2.1 .crit nofun
  have t' := (md ((residue σ.O).comp σ.γ) (up (residue _))).2.2.1 .comp nofun
  rw [show Test.crit.tower n (C.c + b) S 𝔱 = 𝔱.crit n (C.c + b) S from rfl] at t
  rw [show Test.comp.tower n (C.c + b) S 𝔱 = 𝔱.comp n (C.c + b) S from rfl] at t'
  rw [← fibre_eq] at aC
  obtain ⟨e', val, q, pq, wq, un, res, kill, vec⟩ := core' (𝔐 := ((𝔱.fr n S).polys (𝔞.set n)).toSubmonoid) (θ := θ)
    ⟨(eq 1 (Subring.one_mem _)).trans (ThetaCoefficients.val_one o.has), RegularCompressions.theta_mul E.whole.1 (nice E) σ.ker_s th⟩ σ.reg σ.surj σ.ker_π m₀.1 (m₁.1 .ord)
    (three _ (.head _)) (three _ (.tail _ (.head _))) (three _ (.tail _ (.tail _ (.head _)))) (crossing_eqv cr m₁.2.1.symm) (m₁.2.2.2 (wt _) w0)
    (𝔱.cxR_triangle dp E.whole.fits (up σ.π) (wt σ.π) w0)
    (𝔱.cxR_triangle dp E.whole.fits (up (residue _)) (wt (residue _)) ((residue_eq_zero_iff _).2 (le_maximalIdeal (RingHom.ker_ne_top σ.π) w0))) t' t aF
    ((fa .comp nofun).fin _ (unit σ E)) ((F _).baseChange_baseChange₂ (σ.γ.comp σ.f) (residue _)) aC ((fa .crit nofun).nil _ (unit σ E) a ma _)
    (lin supp ((ThetaCoefficients.sum_one o).trans_ne one_ne_zero)) (line_of (fibre_eq σ _) o.2)
  clear m₀ m₁ md cr aF aC t t' three
  obtain ⟨R, _, _, _, f, su, rfl⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : IsDomain R) (f : σ.O →+* R), Surjective f ∧ RingHom.ker f = q :=
    ⟨σ.O ⧸ q, inferInstance, ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective, inferInstance, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have := IsLocalHom.of_surjective f su
  have N := Branches₂.nice E.whole.unob (Branches₂.std_blk (C.c + b))
  obtain ⟨G, ι, ov, ker, on'⟩ := exists_hecke 𝔞 dp E.whole.fits (up f) (ρ := ((f.comp σ.γ).comp σ.f).comp ν.oo) (g := (ResidueField.map f).comp (σ.s.comp (data (OO W) D.K n).toRingHom))
    (E.whole.lineY.finite dp N.prime ((sheet_le_all _).trans N.ge)) (by
      rw [RingHom.ker_comp_of_injective _ (ResidueField.map f).injective]
      exact sup_le ((le_sup_left.trans le_sup_left).trans fx) fun _ m => σ.ker_s.ge ((nice E).ge m))
    (fun a => congrArg (ResidueField.map f) (σ.ov a)) (wt f) (un.map f).supp (val := f ∘ val) (vec f _ le_rfl (bc _ f)) fun v m i => by
      have k : 𝔱.𝔫.hecke _ S _ v.1 i ∈ (𝔱.fr n S).polys (𝔞.set n) := Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩))
      have := (o.1 v m i 1).1
      rw [ThetaCoefficients.val_one o.has, mul_one, one_mul] at this
      exact congrArg (ResidueField.map f) ((res _ k).trans ((eq _ k).trans this))
  exact ⟨⟨R, f, G, val, su, ⟨RingHom.congr_fun ov, ker, on'.has, theta_map (val := residue σ.O ∘ val) (fun T m a c u => (congrArg _ (res T m)).trans (th T m a c u)) (ResidueField.map f)⟩,
    ⟨_, on', (un.map f).supp⟩, ι.symm, ker, e, _, fa .crit nofun, fun z _ o => kill z (o _)⟩,
    fun z => wq ((RingHom.congr_fun ι _).symm.trans ((congrArg G (𝔱.fr n S).iota_wR).trans z))⟩

end ArcCohomologyAlgebra

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
