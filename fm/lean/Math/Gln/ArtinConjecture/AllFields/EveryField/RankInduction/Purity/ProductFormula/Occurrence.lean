import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open ArtinSoluble.CA IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k k' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] [Field k'] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
  {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [Module.Finite W₀ W] {𝒪 : OrdTh D.E W₀} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {𝔰 : Ideal (𝒰 (OO W) D.K n)}
open EdgeLemmas

theorem div_sub {A B G L : Type} {P : Type*} [Monoid P] [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [Algebra A B] [CommRing G] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
    [∀ j, Algebra W₀ (R j)] {m m' 𝔫} {x : Sh.StageRingProduct R →+* A} {y : Sh.Datum (n + 1) (Sh.StageRingProduct R) S} {δ} {γ : B →+* G} {τ} {θ : P →* G} {𝔨} (h : EdgeLemmas.Div m m' 𝔫 x 𝒪 y δ γ τ θ 𝔨)
    [IsAlgClosed k] [CharZero k] {q : G →+* k} (ke : RingHom.ker q = 𝔨) (e)
    (br : ¬ Sh.PatchedCrossing.LeAt (𝔨.comap γ) (𝒪.Th.sheet (δ.map (algebraMap A B))) ((Pat.real 𝒪.κ).toEnds.hat (Sh.endsAt m e) (δ.map (algebraMap A B)))) (a : L → P) :
    SubKer (V := k) (𝔫.ordinaryRestriction (((q.comp γ).comp (algebraMap A B)).comp x) y (𝔫.faces m m' S {e}) (𝔫.faces m m' S ∅)) (fun l => 𝔫.patchedOperatorEnd _ _ (τ (a l)) _) fun l => q (θ (a l)) • 1 := by
  obtain ⟨u, nu, ed⟩ := h.edge
  obtain ⟨c, -, sp, ⟨_, be⟩, -⟩ := ed.face 𝔫 e
  refine subKer_point 𝔫 _ (fun l => τ (a l)) sp c (sub_of_rel (j := Sh.top (n + 1) 𝔫.K) (fun T => faceOp 𝔫 x y m m' e (τ T)) _ _ (fun T => q (θ T)) a (fun κ _ r kr w z => ?_)
    (Sh.HomotopyMultiplicities.finite_homology (be.coeff (ArtinAllFields.OperatorCalculus.tens ((q.comp γ).comp (algebraMap A B)))) (fun z => nu (ke.le z)) _).1)
  exact (map_evalAt q (fun _ => by rfl) (fun _ => by rfl) w).symm.trans (ke.ge (h.occurs ke br r (by rw [kr, ← ke]; rfl) z))

theorem site_face (σ : Site 𝒪 𝔰 ν) (sd : Seed b 𝔶 S 𝔰) (U : IsUnobstructed₃ 𝔶 S) (li : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S))) {𝔞 : LevelAlphabet 𝔱 S} (kz : 𝔞.HasKatz 𝒪 S)
    (fo : Forced S 𝔱 ((zer D b {C.edge}).locus 𝔶 S) C) (b' e) : ∃ (M : GeometricPointModule _ 𝔞.L) (f : _) (s : _ →+* M.k), ν.OnFace b' 𝔞 C .ord e M f ∧ M.Simple ∧
    RingHom.ker s = (zer D b {C.edge}).locus 𝔶 S ∧ M.g = s.comp (data _ _ n).toRingHom ∧ ν.Splits C f (s.comp (C.data₃ _ _).toRingHom) ∧ ∀ l, M.ρ l = 𝔞.val 𝔶 s l • 1 := by
  obtain ⟨θ, th⟩ := σ.exists_th sd U li 𝔞
  obtain ⟨k, _, _, q, ke⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (q : σ.G →+* k), RingHom.ker q = σ.I b {C.edge} :=
    have ⟨L, _, q, ke⟩ := σ.exists_point sd U {C.edge}
    ⟨AlgebraicClosure L, _, inferInstance, _, (RingHom.ker_comp_of_injective q (algebraMap L _).injective).trans ke⟩
  have : CharZero k := TowerConstituents.charZero (((q.comp σ.u).comp (algebraMap (OO W) _)).comp (padicIntHom p (OO W))) fun e => σ.p_notMem sd U _ (ke.le ((map_natCast q p).trans e))
  have := (σ.domain sd U).1
  have mem : ∀ l, 𝔞.ops n l ∈ (𝔱.fr n S).polys (𝔞.set n) := Sum.rec (fun l => Subring.subset_closure (.inl ⟨l, rfl⟩)) fun i => (hkP _ i).2
  refine ⟨line ((q.comp σ.u).comp (data _ _ n).toRingHom) (𝔞.val 𝔶 (q.comp σ.u)), (q.comp σ.γ).comp σ.f, q.comp σ.u,
    ⟨RingHom.ext fun a => congrArg q (σ.gamma_ultrapowerMap a), (σ.disc.map (q.comp σ.γ)).ne_zero, fun _ => ?_, fun h => (h rfl).elim⟩, line_simple _ _,
    by rw [← RingHom.comap_ker, ke, σ.comap_I sd U], rfl, σ.splits sd q ke.ge, fun _ => rfl⟩
  have eq : (line ((q.comp σ.u).comp (data _ _ n).toRingHom) (𝔞.val 𝔶 (q.comp σ.u))).full S = fun l => q (θ ⟨_, mem l⟩) • (1 : Module.End k k) := by
    funext l
    rcases l with l | i <;> refine congrArg (fun c : k => c • (1 : Module.End k k)) ?_
    swap; exact congrArg q (th.hecke i).symm
    obtain ⟨a, c, u, h⟩ := th.frac ⟨_, mem (.inl l)⟩
    obtain ⟨a, c, u, h, e⟩ := Classical.epsilon_spec (p := fun x => ∃ a b, IsUnit (q.comp σ.u b) ∧ (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l) a b ∧ q.comp σ.u b * x = q.comp σ.u a)
      ⟨_, a, c, u.map q, h, mul_div_cancel₀ _ (u.map q).ne_zero⟩
    exact u.mul_left_cancel (e.trans ((congrArg q (th.spec ⟨_, mem (.inl l)⟩ a c h)).symm.trans (q.map_mul ..)))
  rw [eq]
  exact (div_sub (σ.div sd U kz th fo) ke e (σ.branch sd U (by have := cut_cases C; omega) _) (fun l => ⟨_, mem l⟩) :)

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
