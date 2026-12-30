import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.CrystallineLimits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.TameEquations
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Matrix Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem residueMap_algHom_apply {A C : CompleteNoetherianLocalAlgebra E} (f : C.R →ₐ[OE E] A.R) (x : C.R) : rr A (f x) = rr C x := by
  obtain ⟨o, ho⟩ := C.res x
  rw [(residueMap_eq_iff_sub_mem_maximalIdeal C).2 ho]
  refine (residueMap_eq_iff_sub_mem_maximalIdeal A).2 ?_
  have := map_max f ho
  rwa [map_sub, f.commutes] at this

theorem generalLinear_map_residueMap_of_isLift {A : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep n (kl l)} {σ : Rep n A.R}
    (h : IsLift E H ρb (maximalIdeal A.R) σ) {g : G} (hg : g ∈ H) :
    Matrix.GeneralLinearGroup.map (rr A) (σ g) = ρb g :=
  Units.ext (Matrix.ext fun a b => by
    obtain ⟨o, h1, h2⟩ := h.red g hg a b
    exact ((residueMap_eq_iff_sub_mem_maximalIdeal A).2 h1).trans h2)

theorem cov_mono {H : Subgroup G} {ρb : Rep n (kl l)} {S S' : Rep n (Ol l) → Prop} {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep n A.R}
    (hS' : ∀ s, S s → S' s) (hc : Cov H ρb S A ρ) : Cov H ρb S' A ρ := by
  obtain ⟨C, f, σ, hs, hf, hl, hp, hr, hS⟩ := hc
  exact ⟨C, f, σ, hs, hf, hl, hp, hr, fun y s h => hS' _ (hS y s h)⟩

theorem cov_push {H : Subgroup G} {ρb : Rep n (kl l)} {S : Rep n (Ol l) → Prop} {A B : CompleteNoetherianLocalAlgebra E}
    (π : A.R →ₐ[OE E] B.R) (hπ : Function.Surjective π) {ρ : Rep n A.R} (hc : Cov H ρb S A ρ) :
    Cov H ρb S B (push (π : A.R →+* B.R) ρ) := by
  obtain ⟨C, f, σ, hs, hf, hl, hp, hr, hS⟩ := hc
  refine ⟨C, π.comp f, σ, hπ.comp hs, hf, hl, fun g hg => ?_, hr, hS⟩
  refine Units.ext (Matrix.ext fun a b => ?_)
  show π (f ((σ g).val a b)) = π ((ρ g).val a b)
  rw [← hp g hg]
  rfl

theorem covered_of_conj {k : Fld} {P : Ideal Zb} {h : ℕ} (t : At l k P) {ρb : Rep n (kl l)} {A : CompleteNoetherianLocalAlgebra E} {ρ ρ' : Rep n A.R}
    (Z : GL (Fin n) A.R) (hz : ∀ g ∈ loc k P, ρ' g = Z * ρ g * Z⁻¹)
    (hb : ∀ g ∈ loc k P, Matrix.GeneralLinearGroup.map (rr A) (ρ g) = ρb g)
    (hb' : ∀ g ∈ loc k P, Matrix.GeneralLinearGroup.map (rr A) (ρ' g) = ρb g)
    (hc : Cov (loc k P) ρb (TameTaylorWilesSystems.Box n h k P) A ρ) : Cov (loc k P) ρb (TameTaylorWilesSystems.Box n h k P) A ρ' := by
  obtain ⟨C, f, σ, hs, hf, hl, hp, hr, hS⟩ := hc
  have hm : ∀ a b, ∃ x, f x = Z.val a b := fun a b => hs _
  choose m hm using hm
  obtain ⟨W, hW⟩ := GL_lift C (Matrix.of m) (Matrix.GeneralLinearGroup.map (rr A) Z) fun a b => by
    show rr C (m a b) = rr A (Z.val a b)
    rw [← hm a b, residueMap_algHom_apply]
  have hWf : Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) W = Z := Units.ext (Matrix.ext fun a b => by
    show f (W.val a b) = Z.val a b
    rw [hW]; exact hm a b)
  have hWr : Matrix.GeneralLinearGroup.map (rr C) W = Matrix.GeneralLinearGroup.map (rr A) Z :=
    Units.ext (Matrix.ext fun a b => by
      show rr C (W.val a b) = rr A (Z.val a b)
      rw [hW]
      show rr C (m a b) = _
      rw [← hm a b, residueMap_algHom_apply])
  refine ⟨C, f, cj W σ, hs, hf, ⟨?_, ?_, ?_⟩, fun g hg => ?_, hr, fun y s hy => ?_⟩
  · intro a ha b hb
    simp only [cj]
    rw [hl.hom a ha b hb]
    group
  · intro N
    obtain ⟨U, hU, h1⟩ := hl.cont N
    refine ⟨U, hU, fun g hg hgH a b => ?_⟩
    have e : (cj W σ g).val - 1 = W.val * ((σ g).val - 1) * (W⁻¹).val := by
      simp only [cj, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]
    rw [e]
    exact Mm_mul_right_of_Mm _ (Mm_mul_left_of_Mm _ (h1 g hg hgH)) a b
  · intro g hg a b
    obtain ⟨o, ho⟩ := C.res ((cj W σ g).val a b)
    refine ⟨o, ho, ?_⟩
    rw [← (residueMap_eq_iff_sub_mem_maximalIdeal C).2 ho]
    have e1 : Matrix.GeneralLinearGroup.map (rr C) (cj W σ g) = ρb g := by
      have e2 := hb' g hg
      rw [hz g hg, map_mul, map_mul, map_inv, hb g hg] at e2
      simp only [cj, map_mul, map_inv, hWr, generalLinear_map_residueMap_of_isLift hl hg]
      exact e2
    exact congrArg (fun u : GL (Fin n) (kl l) => u.val a b) e1
  · show Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (W * σ g * W⁻¹) = ρ' g
    have e3 : Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (σ g) = ρ g := hp g hg
    rw [map_mul, map_mul, map_inv, hWf, hz g hg, e3]
  · have hmem : ∀ x, (y : C.R →+* Ql l) x ∈ Ol l := fun x => UnitarySimilitudeShimura.Cl.mem_Ol.2 (pt_le C y x)
    let y' : C.R →+* Ol l := RingHom.codRestrict (y : C.R →+* Ql l) (Ol l) hmem
    let s₀ : Rep n (Ol l) := push y' σ
    have hs₀ : IsPt (loc k P) σ (y : C.R →+* Ql l) s₀ := fun g _ => Units.ext (Matrix.ext fun a b => rfl)
    have hb₀ := hS y s₀ hs₀
    have hr₀ : IsRep (loc k P) s₀ := hb₀.1.1.2.2.2
    have e : Iso (loc k P) (gen s₀) (gen s) := ⟨Matrix.GeneralLinearGroup.map (y : C.R →+* Ql l) W, fun g hg => by
      rw [← hy g hg, ← hs₀ g hg]
      show Matrix.GeneralLinearGroup.map (y : C.R →+* Ql l) (W * σ g * W⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      rfl⟩
    exact Crystallinity.InterpolationAveraging.box_of_generic_iso t hr₀ (isRep_iso hr₀ e) e hb₀

theorem conj_of_tr (C : CompleteNoetherianLocalAlgebra E) {H : Subgroup G} {ρb : Rep 2 (kl l)} (hO : Over E H ρb) (hI : Irr H ρb)
    {r r' : Rep 2 C.R} (hl : IsLift E H ρb (maximalIdeal C.R) r) (hl' : IsLift E H ρb (maximalIdeal C.R) r')
    (htr : ∀ g ∈ H, (r g).val.trace = (r' g).val.trace) :
    ∃ Z : GL (Fin 2) C.R, ∀ g ∈ H, r' g = Z * r g * Z⁻¹ := by
  obtain ⟨ρ', hρ⟩ := TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.ex_rho C hO
  have := C.complete
  let rr' : ∀ b : Bool, H →* GL (Fin 2) C.R := fun b => match b with
    | true => MonoidHom.mk' (fun g => r g) fun x y => hl.hom _ x.2 _ y.2
    | false => MonoidHom.mk' (fun g => r' g) fun x y => hl'.hom _ x.2 _ y.2
  obtain ⟨R, -, -, h⟩ := UnitarySimilitudeShimura.carayol C.R Bool (fun _ => C.R) (fun _ => RingHom.id C.R) H 2 rr'
    (fun g => (r g).val.trace) ρ' (fun x h => h true)
    (fun b g => by cases b; exact htr g g.2; rfl) (TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.span_rho C (by norm_num) hO hI ρ' hρ) fun g =>
      TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.kap_inj C (by
        rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.kap_res, residueMap_trace_of_isLift C hl g.2, ← hρ g]
        exact (AddMonoidHom.map_trace (TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.kap C).toAddMonoidHom _).symm)
  obtain ⟨X₁, h₁⟩ := h true
  obtain ⟨X₂, h₂⟩ := h false
  refine ⟨X₂ * X₁⁻¹, fun g hg => ?_⟩
  have hid : ∀ u : GL (Fin 2) C.R, Matrix.GeneralLinearGroup.map (RingHom.id C.R) u = u := fun u =>
    Units.ext (Matrix.ext fun a b => rfl)
  have e1 : r g = X₁ * R ⟨g, hg⟩ * X₁⁻¹ := by
    have := h₁ ⟨g, hg⟩
    rw [hid] at this
    exact this
  have e2 : r' g = X₂ * R ⟨g, hg⟩ * X₂⁻¹ := by
    have := h₂ ⟨g, hg⟩
    rw [hid] at this
    exact this
  rw [e1, e2]
  group

theorem TWc_push_algHom {k : Fld} {P : Ideal Zb} {φ : G} {α β : OE E} {A B : CompleteNoetherianLocalAlgebra E} (π : A.R →ₐ[OE E] B.R) {ρ : Rep 2 A.R}
    {d₁ d₂ : G → A.R} (h : TaylorWilesSplitCondition k P φ α β A ρ d₁ d₂) :
    TaylorWilesSplitCondition k P φ α β B (push (π : A.R →+* B.R) ρ) (fun g => π (d₁ g)) fun g => π (d₂ g) := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := h
  let p : A.R →+* B.R := π
  refine ⟨e.map p, ?_, ?_, fun g hg => ?_, fun g hg => ?_, fun x y => ?_⟩
  · rw [← matrix_map_ringHom_mul, h1]
  · rw [← tr_map, h2, map_one]
  · show (ρ g).val.map p * e.map p = e.map p * (ρ g).val.map p
    rw [← matrix_map_ringHom_mul, ← matrix_map_ringHom_mul, h3 g hg]
  · show (ρ g).val.map p = p (d₁ g) • e.map p + p (d₂ g) • (1 - e.map p)
    rw [h4 g hg, matrix_map_ringHom_add₂, map_smul', map_smul', matrix_map_ringHom_sub₂, matrix_map_ringHom_one₂]
  · have e1 : ((push p ρ φ).val - (algebraMap _ B.R α • e.map p + algebraMap _ B.R β • (1 - e.map p))) =
        ((ρ φ).val - (algebraMap _ A.R α • e + algebraMap _ A.R β • (1 - e))).map p := by
      rw [matrix_map_ringHom_sub₂, matrix_map_ringHom_add₂, map_smul', map_smul', matrix_map_ringHom_sub₂, matrix_map_ringHom_one₂]
      have a1 : p (algebraMap _ A.R α) = algebraMap _ B.R α := π.commutes α
      have a2 : p (algebraMap _ A.R β) = algebraMap _ B.R β := π.commutes β
      rw [a1, a2]
      rfl
    rw [e1]
    exact map_max π (h5 x y)

theorem Ihc_push_ringHom {k : Fld} {P : Ideal Zb} {A B : Type} [CommRing A] [CommRing B] (p : A →+* B) {ρ : Rep 2 A}
    {c₁ c₂ : G → A} (h : Ihc k P ρ c₁ c₂) : Ihc k P (push p ρ) (fun g => p (c₁ g)) fun g => p (c₂ g) := fun g hg => by
  show ((ρ g).val.map p).charpoly = _
  rw [Matrix.charpoly_map, h g hg, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_C]
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

structure GluedFontaineLaffailleRep (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (w₀ : Pl F) (X : Finset (Pl F)) (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R)
    (R : Rep 2 A.R) : Prop where
  fin : Finite A.R
  surj : Function.Surjective ev
  typ : TypedGaloisConditions D ρb w₀ X A (ev : D.T₀ →+* A.R) R
  fl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (∀ w, TameTaylorWilesSystems.Ov w P → w ≠ w₀ ∧ w ≠ cP (E := F) w₀) →
    Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A R

theorem ex_pi {A₂ A : CompleteNoetherianLocalAlgebra E} (ev₂ : D.T₀ →ₐ[OE E] A₂.R) (evF : D.T₀ →ₐ[OE E] A.R) (s₂ : Function.Surjective ev₂)
    (h : ∀ x, ev₂ x = 0 → evF x = 0) : ∃ π : A₂.R →ₐ[OE E] A.R, ∀ x, π (ev₂ x) = evF x := by
  let r : A₂.R →+* A.R := RingHom.liftOfSurjective (ev₂ : D.T₀ →+* A₂.R) s₂
    ⟨(evF : D.T₀ →+* A.R), fun x hx => h x hx⟩
  have hr : ∀ x, r (ev₂ x) = evF x := fun x =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have hc : ∀ o : OE E, r (algebraMap _ _ o) = algebraMap _ _ o := fun o => by
    rw [← ev₂.commutes o]
    exact (hr _).trans (evF.commutes o)
  exact ⟨{ r with commutes' := hc }, hr⟩

theorem glue2 {ρb : Rep 2 (kl l)} (hres : Res F E ρb) {w₀ w₁ : Pl F} (hw : w₁ ≠ w₀ ∧ w₁ ≠ cP (E := F) w₀)
    {X₁ X₂ : Finset (Pl F)} (hX : Disjoint X₁ X₂) {A₁ A₂ : CompleteNoetherianLocalAlgebra E} {ev₁ : D.T₀ →ₐ[OE E] A₁.R}
    {ev₂ : D.T₀ →ₐ[OE E] A₂.R} {R₁ : Rep 2 A₁.R} {R₂ : Rep 2 A₂.R} (h₁ : GluedFontaineLaffailleRep D ρb w₀ X₁ A₁ ev₁ R₁)
    (h₂ : GluedFontaineLaffailleRep D ρb w₁ X₂ A₂ ev₂ R₂) (hne : RingHom.ker ev₁ ⊔ RingHom.ker ev₂ ≠ ⊤) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧ Function.Surjective ev ∧
      MatchesHeckeType D ρb A ev ρ ∧ RingHom.ker ev = RingHom.ker ev₁ ⊔ RingHom.ker ev₂ := by
  have s₁ := h₁.surj
  have s₂ := h₂.surj
  have := h₁.fin
  have := h₂.fin
  let J' : Ideal A₁.R := (RingHom.ker ev₂).map (ev₁ : D.T₀ →+* A₁.R)
  have memJ : ∀ x, ev₁ x ∈ J' ↔ x ∈ RingHom.ker ev₁ ⊔ RingHom.ker ev₂ := fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ s₁).1 hx
      have e' : ev₁ y = ev₁ x := e
      have h1 : x - y ∈ RingHom.ker ev₁ := by
        rw [RingHom.mem_ker, map_sub, e', sub_self]
      have := add_mem ((le_sup_left : RingHom.ker ev₁ ≤ RingHom.ker ev₁ ⊔ RingHom.ker ev₂) h1)
        ((le_sup_right : RingHom.ker ev₂ ≤ RingHom.ker ev₁ ⊔ RingHom.ker ev₂) hy)
      simpa using this
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      have e : ev₁ (a + b) = ev₁ b := by
        rw [map_add, (RingHom.mem_ker).1 ha, zero_add]
      rw [e]
      exact Ideal.mem_map_of_mem (ev₁ : D.T₀ →+* A₁.R) hb
  have hJ : J' ≤ maximalIdeal A₁.R := le_maximalIdeal fun e => hne (by
    have h1 : ev₁ 1 ∈ J' := by rw [e]; exact Submodule.mem_top
    exact (Ideal.eq_top_iff_one _).2 ((memJ 1).1 h1))
  let A := quotientCompleteLocal A₁ J' hJ
  let q := DerivedPatching.UltrafilterChevalleyLimit.qm A₁ J' hJ
  have qs := DerivedPatching.UltrafilterChevalleyLimit.quotient_map_surjective A₁ J' hJ
  let evF : D.T₀ →ₐ[OE E] A.R := q.comp ev₁
  have kerF : RingHom.ker evF = RingHom.ker ev₁ ⊔ RingHom.ker ev₂ := by
    ext x
    rw [RingHom.mem_ker, ← memJ]
    exact DerivedPatching.UltrafilterChevalleyLimit.quotient_map_eq_zero_iff₂ A₁ J' hJ
  have sF : Function.Surjective evF := qs.comp s₁
  have finA : Finite A.R := Finite.of_surjective q qs
  obtain ⟨π, hπ⟩ := ex_pi ev₂ evF s₂ fun x hx => by
    have : x ∈ RingHom.ker evF := by
      rw [kerF]; exact (le_sup_right : RingHom.ker ev₂ ≤ RingHom.ker ev₁ ⊔ RingHom.ker ev₂) ((RingHom.mem_ker).2 hx)
    exact (RingHom.mem_ker).1 this
  have πs : Function.Surjective π := fun a => by
    obtain ⟨x, rfl⟩ := sF a
    exact ⟨ev₂ x, hπ x⟩
  let ρ : Rep 2 A.R := push (q : A₁.R →+* A.R) R₁
  let ρ' : Rep 2 A.R := push (π : A₂.R →+* A.R) R₂
  have hL : IsLift E (Gal F) ρb (maximalIdeal A.R) ρ :=
    lift_push h₁.typ.lift q fun r hr => Ideal.mem_comap.2 (map_max q hr)
  have hL' : IsLift E (Gal F) ρb (maximalIdeal A.R) ρ' :=
    lift_push h₂.typ.lift π fun r hr => Ideal.mem_comap.2 (map_max π hr)
  have t1 : ∀ w ∉ D.B ∪ X₁, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
      (ρ φ⁻¹).val.trace = evF (D.t w) := fun w hw hc P φ hO hφ => by
    show ((R₁ φ⁻¹).val.map (q : A₁.R →+* A.R)).trace = _
    rw [← tr_map, h₁.typ.tr w hw hc P φ hO hφ]
    rfl
  have t2 : ∀ w ∉ D.B ∪ X₂, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
      (ρ' φ⁻¹).val.trace = evF (D.t w) := fun w hw hc P φ hO hφ => by
    show ((R₂ φ⁻¹).val.map (π : A₂.R →+* A.R)).trace = _
    rw [← tr_map, h₂.typ.tr w hw hc P φ hO hφ]
    exact hπ _
  have htrc : ∀ g ∈ Gal F, (ρ g).val.trace = (ρ' g).val.trace := fun g hg => by
    obtain ⟨s, ⟨w, P, φ, hw', hc, hO, hφ, rfl⟩, hs⟩ := near (A := fun _ : Bool => A)
      (ρ := fun b => if b then ρ else ρ') _ (GeometricFrobeniusDensity.dens hres.bs.2.2 (D.B ∪ X₁ ∪ X₂))
      (by rintro _ ⟨w, P, φ, -, -, -, hφ, rfl⟩; exact inv_mem hφ.1)
      (fun b => by cases b; exact hL'.cont; exact hL.cont)
      (fun b => by cases b; exact hL'.hom; exact hL.hom) hg
    have hs1 : ρ φ⁻¹ = ρ g := by simpa using hs true
    have hs2 : ρ' φ⁻¹ = ρ' g := by simpa using hs false
    simp only [Finset.mem_union, not_or] at hw'
    rw [← hs1, ← hs2, t1 w (by simp [hw'.1.1, hw'.1.2]) hc P φ hO hφ,
      t2 w (by simp [hw'.1.1, hw'.2]) hc P φ hO hφ]
  obtain ⟨Z, hZ⟩ := conj_of_tr A hres.ovr hres.irr hL hL' htrc
  refine ⟨A, evF, ρ, finA, sF, ⟨hL, fun g hg => ?_, fun w hw' hwl P hO g hg => ?_,
    fun w hw' hc P φ hO hφ => ?_, fun P hP hl' => ?_, fun w a b P φ β hO hφ hβ => ?_,
    fun w hw' hb hn P hO => ?_⟩, kerF⟩
  · have e := congrArg (q : A₁.R →+* A.R) (h₁.typ.det g hg)
    rw [map_mul, map_one, RingHom.map_det] at e
    have a : (q : A₁.R →+* A.R) (algebraMap _ _ (PolarisedDeformation.integralCyclotomicChar E g)) = algebraMap _ _ (PolarisedDeformation.integralCyclotomicChar E g) := q.commutes _
    rw [a] at e
    exact e
  · by_cases hx : w ∈ X₁
    · have hx2 : w ∉ X₂ := Finset.disjoint_left.1 hX hx
      have e1 : R₂ g = 1 := h₂.typ.unr w (by simp [hw', hx2]) hwl P hO g hg
      have e2 : ρ' g = 1 := by
        show Matrix.GeneralLinearGroup.map (π : A₂.R →+* A.R) (R₂ g) = 1
        rw [e1, map_one]
      have e3 := hZ g hg.2
      rw [e2] at e3
      have : ρ g = Z⁻¹ * 1 * Z := by rw [e3]; group
      simpa using this
    · have e1 : R₁ g = 1 := h₁.typ.unr w (by simp [hw', hx]) hwl P hO g hg
      show Matrix.GeneralLinearGroup.map (q : A₁.R →+* A.R) (R₁ g) = 1
      rw [e1, map_one]
  · by_cases hx : w ∈ X₁
    · have hx2 : w ∉ X₂ := Finset.disjoint_left.1 hX hx
      rw [htrc _ (inv_mem hφ.1)]
      exact t2 w (by simp [hw', hx2]) hc P φ hO hφ
    · exact t1 w (by simp [hw', hx]) hc P φ hO hφ
  · by_cases hall : ∀ w, TameTaylorWilesSystems.Ov w P → w ≠ w₀ ∧ w ≠ cP (E := F) w₀
    · exact cov_push q qs (h₁.fl P hP hl' hall)
    · push Not at hall
      obtain ⟨w, hO, hwo⟩ := hall
      have hcc : ∀ w : Pl F, cP (E := F) (cP (E := F) w) = w := UnitaryLift.conjPlace_conjPlace₆
      have hall2 : ∀ w', TameTaylorWilesSystems.Ov w' P → w' ≠ w₁ ∧ w' ≠ cP (E := F) w₁ := fun w' hO' => by
        have e : w' = w := IsDedekindDomain.HeightOneSpectrum.ext (hO'.2.symm.trans hO.2)
        rw [e]
        by_cases h0 : w = w₀
        · rw [h0]
          refine ⟨fun e1 => hw.1 e1.symm, fun e1 => hw.2 ?_⟩
          rw [e1, hcc]
        · have h1 := hwo h0
          rw [h1]
          refine ⟨fun e1 => hw.2 e1.symm, fun e1 => hw.1 ?_⟩
          have := congrArg (cP (E := F)) e1
          rw [hcc, hcc] at this
          exact this.symm
      have c1 : Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ' := cov_push π πs (h₂.fl P hP hl' hall2)
      have t : At l F P := ⟨inferInstance, hP, hl'⟩
      exact covered_of_conj t Z⁻¹ (fun g hg => by rw [hZ g hg.2]; group) (fun g hg => generalLinear_map_residueMap_of_isLift hL' hg.2)
        (fun g hg => generalLinear_map_residueMap_of_isLift hL hg.2) c1
  · exact TWc_push_algHom q (h₁.typ.tw w a b P φ (D.u w) β hO hφ rfl hβ)
  · exact Ihc_push_ringHom (q : A₁.R →+* A.R) (h₁.typ.ih w hw' hb hn P hO)
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem lift_mono {n : ℕ} {H H' : Subgroup G} (hle : H' ≤ H) {ρb : Rep n (kl l)} {A : Type} [CommRing A]
    [Algebra (OE E) A] {𝔞 : Ideal A} {ρ : Rep n A} (h : IsLift E H ρb 𝔞 ρ) : IsLift E H' ρb 𝔞 ρ :=
  ⟨fun a ha b hb => h.hom a (hle ha) b (hle hb), fun N => by
    obtain ⟨U, hU, h'⟩ := h.cont N; exact ⟨U, hU, fun g hg hgH => h' g hg (hle hgH)⟩,
    fun g hg => h.red g (hle hg)⟩

theorem exists_gluedFontaineLaffailleRep_ker_eq_iInf (hcw : CovWDescC) (hls : LargeSplit) {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {w₀ : Pl F}
    {X : Finset (Pl F)} {I : Type} [Finite I] [Nonempty I] (c : I → Pc D E') (hP : ∀ i, PieceHypotheses ι ρb (c i) w₀ X)
    (ρ : ∀ i, Rep 2 (c i).T.R) (hT : ∀ i, PieceType₂ D ρb w₀ X (c i).T (c i).ev (ρ i))
    (hsplit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (R : Rep 2 A.R), GluedFontaineLaffailleRep D ρb w₀ X A ev R ∧
      RingHom.ker ev = ⨅ i, RingHom.ker (c i).ev := by
  obtain ⟨A, ev, R, p, Y, h⟩ := run c hP ρ hT
  refine ⟨A, ev, R, ⟨h.fin, h.surj, h.typ, fun P hPm hl hw => ?_⟩, h.ker⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have t : At l F P := ⟨inferInstance, hPm, hl⟩
  have fdE := (hP i₀).ok.fd
  have hLoc : IsLift E (loc F P) ρb (maximalIdeal A.R) R := lift_mono inf_le_right h.typ.lift
  have hcW : DerivedPatching.CoveredByFlatLiftAfterInjection (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A R :=
    hcw l E E' A I (fun i => (c i).T) p (loc F P) 2 ρb (TameTaylorWilesSystems.Box 2 1 F P) R ρ Y (hP i₀).le fdE (hP i₀).fd h.fin
      (fun i => (hP i).pc.fin) h.inj h.max h.alg
      (fun s s' r r' ⟨Z, hZ⟩ hb => Crystallinity.InterpolationAveraging.box_of_generic_iso t r r' ⟨Z, hZ⟩ hb) hLoc (fun i g hg => h.cj i g hg.2)
      (fun i => cov_mono (fun s hs => hs.1) ((hT i).fl P hPm hl hw))
  exact DerivedPatching.B.covOfM l 2 1 E F P ρb A R t fdE (hls l E F P hPm hl (hsplit P hPm hl)) h.fin hLoc hcW

theorem exists_place_over_prime₃ (F : Fld) [NumberField F] (l : ℕ) [Fact l.Prime] : ∃ w : Pl F, w ∈ UnitaryTraceFormula.ovP F l := by
  have pl : l.Prime := Fact.out
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  have hinj : Function.Injective (algebraMap ℤ (𝓞 F)) := RingHom.injective_int _
  obtain ⟨Q, hQ1, hQ2⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 F) (Ideal.span {(l : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hl : (l : 𝓞 F) ∈ Q := by
    have h1 : (l : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 F)) := by
      rw [hQ2]; exact Ideal.subset_span rfl
    simpa using h1
  refine ⟨⟨Q, hQ1.isPrime, fun e => ?_⟩, hl⟩
  rw [e, Ideal.mem_bot] at hl
  exact pl.ne_zero (by exact_mod_cast hl)

theorem exists_finite_ext_isPrimitiveRoot (E : Cf l) (M : ℕ) (hM : 0 < M) (hE : FiniteDimensional ℚ_[l] E) :
    ∃ E₁ : Cf l, E ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∃ ζ : OE E₁, IsPrimitiveRoot ζ M := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : PadicAlgCl l, IsPrimitiveRoot ζ M :=
    HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) M
  have hi : IsIntegral ℚ_[l] ζ := Algebra.IsIntegral.isIntegral ζ
  have := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[l] {ζ}, le_sup_left, inferInstance, ?_⟩
  have hm : ζ ∈ OE (E ⊔ IntermediateField.adjoin ℚ_[l] {ζ}) :=
    ⟨(le_sup_right : _ ≤ E ⊔ IntermediateField.adjoin ℚ_[l] {ζ}) (IntermediateField.mem_adjoin_simple_self ℚ_[l] ζ),
      UnitarySimilitudeShimura.Cl.mem_Ol.2 (TameTaylorWilesSystems.ParahoricCharacters.norm_root (n := M) hM.ne' hζ.pow_eq_one).le⟩
  exact ⟨⟨ζ, hm⟩, IsPrimitiveRoot.of_map_of_injective (f := (OE _).subtype) (hf := Subtype.val_injective) hζ⟩

theorem two_le_residueCard₆ (w : Pl F) : 2 ≤ qw w := by
  have h0 : qw w ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : qw w ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega

theorem glue_of (hcw : CovWDescC) (hls : LargeSplit) (h3 : ThirdPlaceExists) : Glue := by
  refine ⟨60, ?_⟩
  intro l _ F _ _ ι E D ρb 𝔞 δ hL hok hres hDS hpc
  have hsplit := hL.2
  obtain ⟨w₀, hw₀⟩ := exists_place_over_prime₃ F l
  obtain ⟨w₁, hw₁, hne0, hne1⟩ := h3 l F hres.bs.1 hsplit w₀ hw₀
  set M : ℕ := 53 * ∏ w ∈ D.Y, (qw w - 1) with hMd
  have hM : 0 < M := Nat.mul_pos (by norm_num) (Finset.prod_pos fun w _ => by
    have := two_le_residueCard₆ w
    omega)
  obtain ⟨E₁, hE₁, fd₁, ζ, hζ⟩ := exists_finite_ext_isPrimitiveRoot E M hM hok.fd
  have pr : ∀ n, n ∣ M → ∀ E' : Cf l, E₁ ≤ E' → ∃ ζ' : OE E', IsPrimitiveRoot ζ' n := fun n hn E' hle => by
    obtain ⟨a, e⟩ := hn
    have hsub : OE E₁ ≤ OE E' := fun _ ho => ⟨hle ho.1, ho.2⟩
    have h1 : IsPrimitiveRoot (ζ ^ a) n := hζ.pow hM (by rw [e, mul_comm])
    exact ⟨Subring.inclusion hsub (ζ ^ a),
      h1.map_of_injective (f := Subring.inclusion hsub) (Subring.inclusion_injective hsub)⟩
  have mkH : ∀ (E' : Cf l) (_ : E₁ ≤ E') (_ : FiniteDimensional ℚ_[l] E') (c : Pc D E') (w : Pl F)
      (X : Finset (Pl F)), w ∈ UnitaryTraceFormula.ovP F l → (∀ w ∈ X, cP (E := F) w ∈ X) → c.Ok ρb w X →
      (∀ θ R, Adm c X θ R → IsLimitOfGL4CuspForms ι c w X θ R) → PieceHypotheses ι ρb c w X := fun E' hle fd' c w X hw hx hc hlf => by
    exact ⟨hok, hw, hx, hres, hc, fd', hE₁.trans hle, pr 53 (Dvd.intro _ rfl) E' hle, hL.1, hlf⟩
  have pcy : ∀ E' : Cf l, E₁ ≤ E' → PcY D E' := fun E' hle v hv n _ _ _ hq => by
    refine pr n ?_ E' hle
    have h2 := two_le_residueCard₆ v
    have h1 : n ∣ qw v - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hq.symm
    exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem (fun w => qw w - 1) hv)) 53
  obtain ⟨E', X₁, I₁, fI₁, c₁, hE', fd', hd₁, hx₁, hpw₁, hc₁⟩ := hDS w₀ hw₀ D.B E₁ hE₁ fd₁
  obtain ⟨E'', X₂, I₂, fI₂, c₂, hE'', fd'', hd₂, hx₂, hpw₂, hc₂⟩ := hDS w₁ hw₁ (D.B ∪ X₁) E₁ hE₁ fd₁
  have top_of : ∀ (J : Ideal D.T₀), J = ⊤ → J ^ δ ≤ 𝔞 → 𝔞 = ⊤ := fun J e h => by
    rw [e, Ideal.top_pow] at h
    exact top_le_iff.1 h
  rcases isEmpty_or_nonempty I₁ with e₁ | e₁
  · exact Or.inl (top_of _ (iInf_of_empty _) hpw₁)
  rcases isEmpty_or_nonempty I₂ with e₂ | e₂
  · exact Or.inl (top_of _ (iInf_of_empty _) hpw₂)
  have hP₁ : ∀ i, PieceHypotheses ι ρb (c₁ i) w₀ X₁ := fun i => mkH E' hE' fd' _ w₀ X₁ hw₀ hx₁ (hc₁ i).1 (hc₁ i).2
  have hP₂ : ∀ i, PieceHypotheses ι ρb (c₂ i) w₁ X₂ := fun i => mkH E'' hE'' fd'' _ w₁ X₂ hw₁ hx₂ (hc₂ i).1 (hc₂ i).2
  have hd₂' : Disjoint X₂ D.B := hd₂.mono_right Finset.subset_union_left
  have hX : Disjoint X₁ X₂ := (hd₂.mono_right Finset.subset_union_right).symm
  have r₁ := fun i => hpc E' (c₁ i) w₀ X₁ (hP₁ i) (pcy E' hE') hd₁
  have r₂ := fun i => hpc E'' (c₂ i) w₁ X₂ (hP₂ i) (pcy E'' hE'') hd₂'
  choose ρ₁ hT₁ using r₁
  choose ρ₂ hT₂ using r₂
  obtain ⟨A₁, ev₁, R₁, hF₁, hk₁⟩ := exists_gluedFontaineLaffailleRep_ker_eq_iInf hcw hls c₁ hP₁ ρ₁ hT₁ hsplit
  obtain ⟨A₂, ev₂, R₂, hF₂, hk₂⟩ := exists_gluedFontaineLaffailleRep_ker_eq_iInf hcw hls c₂ hP₂ ρ₂ hT₂ hsplit
  rw [← hk₁] at hpw₁
  rw [← hk₂] at hpw₂
  have hpow : (RingHom.ker ev₁ ⊔ RingHom.ker ev₂) ^ (2 * δ) ≤ 𝔞 := by
    rw [two_mul]
    exact Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le hpw₁ hpw₂)
  by_cases hne : RingHom.ker ev₁ ⊔ RingHom.ker ev₂ = ⊤
  · left
    rw [hne, Ideal.top_pow] at hpow
    exact top_le_iff.1 hpow
  · right
    obtain ⟨A, ev, ρ, f1, f2, f3, f4⟩ := glue2 hres ⟨hne0, hne1⟩ hX hF₁ hF₂ hne
    exact ⟨A, ev, ρ, f1, f2, f3, f4 ▸ hpow⟩
end LocalGlobalTorsion.T.RepresentationGluing
end
end
