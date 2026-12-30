import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.KuriharaRatio.Derivatives
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Model
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.ModelEigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.Eigenvalues
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.KuriharaRatioDerivatives
open ArtinSoluble Gal RankInduction₂ MC.GreenLemmaOverField IsLocalRing
open scoped Matrix TensorProduct
variable {p n : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {k : Kind O D} {τ : Line k S}

section
variable {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {α : E.Λ} {χ : τ.T.LevelClassGroup →* Oˣ} {B : Type} [CommRing B] [CA.IsCNL B] [PComplete p B]

theorem simple_iff {M : Mat n R} : Simple (M - 1).charpoly α ↔ α - 1 ∈ maximalIdeal E.Λ ∧ (M.map R.r).charpoly.IsRoot (algebraMap _ _ α) ∧
    (M.map R.r).charpoly.derivative.eval (algebraMap _ _ α) ≠ 0 := by
  rw [RetractionPrimitivity.charpoly_sub_one, show (M.map R.r).charpoly = _ from M.charpoly_map R.r.toRingHom, ← show R.r.toRingHom _ = _ from Lat.r_const (R := R) α,
    Polynomial.derivative_map, Polynomial.IsRoot, Polynomial.eval_map_apply, Polynomial.eval_map_apply]
  constructor <;> exact fun ⟨a, b, c⟩ => ⟨a, by simpa using b, by simpa [Polynomial.derivative_comp] using c⟩

theorem unit_jet [Algebra O B] (sm : Line.IsSmall χ) (y : Tay E B R) (l : IsLocalHom y.pt) {ρ : MatRep D.K.G (Fin (n + 1)) B} (h : MC.Small τ.T ρ) {x : D.K.G → Mat n R}
    (e : ∀ g, (ρ g).map y.f = k.rep x g) (s : Simple (x (frob τ.q.1) - 1).charpoly α) (f : R →ₐ[E.κ] R') {x' : D.K.G → Mat n R'} (ex : ∀ g, (x g).map f = x' g)
    (un : IsUnit (τ.der χ (k.KuriharaMeasure τ.T' x') (x' (frob τ.q.1) - 1).charpoly α τ.lam)) {F : τ.T'.LevelClassGroup → R} (c : IsCont E.Λ F)
    (eF : ∀ g, R.r (padicIntHom p O (τ.lam g).toAdd • τ.twist χ (x (frob τ.q.1) - 1).charpoly α g) = R.r (F g)) :
    IsUnit (integ (y.f ∘ meas (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T')) F) := by
  have : IsLocalHom (y.map f).pt := l
  obtain ⟨-, u, -, H⟩ := τ.der_Xi sm (y.map f) h (x := x') (α := α)
    (fun g => (congrArg (Matrix.map · f) (e g)).trans (by simp only [Kind.rep, ← ex]; split <;> rfl))
    (by rwa [simple_iff, ← ex, Matrix.map_map, show R'.r ∘ f = R.r from funext (Lat.r_map f), ← simple_iff])
  rw [H] at un
  refine (GenericTwists.isUnit_congr (p := p) (y.isMeas _) ?_ c eF).1 ((τ.ratio_map sm s (y.isMeas _) f).2.1 ?_)
  · exact (IsCont.padic (PComplete.mem_maximalIdeal p E.Λ) ((algebraMap O E.Λ).comp (padicIntHom p O)) (continuous_toAdd.comp τ.lam.continuous)).smul
      ((τ.twist_eq_iff sm s _).1 rfl).1
  · rw [← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, RingHom.coe_coe, ex]
    exact isUnit_of_dvd_unit (Dvd.intro_left _ rfl) un

open scoped NearRatio in
theorem fits_sub (sm : Line.IsSmall χ) {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (fin : Module.Finite O E.Λ) (l : plainSolutionIdeal O 0 D.F S ≤ RingHom.ker z) (fit : τ.Fits χ z α) {j} (lt : j < n)
    (t : z ((uP O D Empty n).t ⟨j, lt⟩) = 0) (r : (RetractionPrimitivity.mx (z.comp (subSolutionHom O D n 0 j)) (frob τ.q.1)).charpoly.IsRoot α) : τ.Fits χ (z.comp (subSolutionHom O D n 0 j)) α := by
  have h : z.toRingHom.Finite := .of_comp_finite (f := algebraMap O _) (by rwa [AlgHom.toRingHom_eq_coe, z.comp_algebraMap, RingHom.finite_algebraMap])
  have : IsLocalHom z := ⟨fun a u => by_contra fun n =>
    (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ h.to_isIntegral (maximalIdeal E.Λ))).ge (x := a) n u⟩
  obtain ⟨R, x, rfl, ker⟩ : ∃ (R : _) (x : Tay E (PlainUniversalRingEmpty O D n) R), x.pt = z ∧ ∀ a, z a = 0 → x.f a = 0 :=
    ⟨_, NearRatio.cst z, rfl, fun a e => (congrArg (algebraMap E.Λ E.κ) e).trans (map_zero _)⟩
  exact (Line.Γ_sub sm (x := x) (fun a m => ker a (l m)) fit ⟨j, lt⟩ (ker _ t) ((RetractionPrimitivity.root_iff _ τ.q).2 r)).1
end

variable {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C] {N : Num O C} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {σ : Site k u} {P : Pt S N B} {i : Fin D.N}
  {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ} (M : GreenLemma.Mod S x η a) (χ : σ.𝒯.G →* Oˣ) (on : a.MatchesLineData τ)

def ofO : O →+* M.B := (algebraMap N.Λ M.B).comp (algebraMap O N.Λ)
def chr : σ.𝒯.G →* M.Bˣ := (Units.map (ofO M).toMonoidHom).comp χ
def tws : a.T.LevelClassGroup →* M.Bˣ := (chr M χ).comp a.r.φ.toMonoidHom * (M.η'.comp a.r.φ.toMonoidHom * M.ψ.comp a.lam.toMonoidHom)
def low : τ.T'.LevelClassGroup →* a.T.LevelClassGroup := (Cl.map le_rfl (on.T.ge.trans τ.le'.le) : τ.T'.LevelClassGroup →ₜ* a.T.LevelClassGroup).toMonoidHom
theorem low_toCl (g) : low on (τ.T'.toCl g) = a.T.toCl g := by
  have := Cl.map_cl (le_refl D.K.G) (show a.T.set ⊆ τ.T'.set from on.T.ge.trans τ.le'.le) g.2
  rwa [cl_coe, cl_coe] at this

theorem i_ofO (c) : M.i (ofO M c) = algebraMap O R c := M.comm _
theorem small_y : MC.Small a.T M.y := ⟨M.isRep.mono (le_sup_right.trans M.aim.deep.le : S ≤ _), M.y_one, M.aim.ne⟩
theorem tw_toCl {M : Type} [Monoid M] {T} (l : a.T ≤ T) (χ : σ.𝒯.G →* M) (g) : a.tw T χ (T.toCl g) = χ (a.r.φ (a.T.toCl g)) :=
  congrArg χ (T.desc_toCl (χ := (a.r.φ.comp a.T.toCl).toMonoidHom)
    (.mono (S := a.T) (fun g m => (congrArg a.r.φ (show a.T.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 m)).trans (map_one _)) l) g)

theorem twist_y : M.y.twist (((tws M χ).comp (low on)).comp τ.T'.toCl.toMonoidHom) = M.Y.twist ((chr M χ).comp (a.r.φ.comp a.T.toCl).toMonoidHom) :=
  MonoidHom.ext fun g => by simp [tws, GreenLemma.Mod.Y, low_toCl, mul_smul]

variable {χ} (sm : Line.IsSmall χ)
include sm in
theorem small_character : IsResiduallyTrivial₂ (chr M χ) := fun g => by
  have : ofO M _ ∈ _ := map_nonunit (algebraMap N.Λ M.B) _ (map_nonunit (algebraMap O N.Λ) _ (sm g))
  rwa [map_sub, map_one] at this

theorem mul_sub_one_mem_ideal {B : Type} [CommRing B] {I : Ideal B} {a b : Bˣ} (h : a.1 - 1 ∈ I) (k : b.1 - 1 ∈ I) : (a * b).1 - 1 ∈ I := by simpa using I.mul_sub_mul_mem h k

include sm in
theorem sm_tws_comp_low : IsResiduallyTrivial₂ ((tws M χ).comp (low on)) := fun _ =>
  have (g : σ.𝒯.G) : (M.η' g).1 - 1 ∈ maximalIdeal M.B := fun u => (u.map M.res).ne_zero (by rw [map_sub, M.η_one, map_one, sub_self])
  mul_sub_one_mem_ideal (small_character M sm _) (mul_sub_one_mem_ideal (this _) (M.ψ_one _))

include M on

theorem char_Y : (M.Y (frob τ.q.1)).charpoly = (M.Y a.g).charpoly := by
  have e : a.T.toCl.toMonoidHom _ = a.T.toCl.toMonoidHom _ := on.cl
  simp only [GreenLemma.Mod.Y, MatRep.twist_apply, MonoidHom.comp_apply, e]; exact ModelEigenvalues.charpoly_conj M.isRep M.y_one on.conj _

theorem char_x : (x.sol.mat (frob τ.q.1)).charpoly = (x.sol.mat a.g).charpoly := by
  have key {g h} (c : RetractionPrimitivity.IsConjugateInProP S g h) := congrArg (Polynomial.map M.i) (RetractionPrimitivity.charpoly_eq_of_conj₃ M.isRep M.y_one c)
  simp only [← Matrix.charpoly_map, M.y_eq, Kind.rep] at key
  generalize x.sol.mat = X at key
  split_ifs at key
  · simpa using key (g := (frob τ.q.1)⁻¹) (h := a.g⁻¹) fun G _ _ f a b c => by rw [map_inv, map_inv]; exact (on.conj G f a b c).imp fun _ h => h.inv_right
  · exact key on.conj

theorem simple : Simple (E := N.E) (x.sol.mat (frob τ.q.1) - 1).charpoly a.α := by
  have e (X : Mat (2 * D.b) R) : (X.map R.r).charpoly = _ := X.charpoly_map R.r.toRingHom
  have r := M.root.map (f := R.r.toRingHom)
  rw [show R.r.toRingHom (M.i _) = _ from M.res_eq _, M.ψ_res, ← e] at r
  rw [simple_iff, e, char_x M on, ← e]
  refine ⟨?_, r, M.simple.eval₂_derivative_ne_zero (.id _) r⟩
  have := map_nonunit M.res _ (M.ψ_one (.ofAdd (if k.dual then 1 else -1)))
  rwa [map_sub, M.ψ_res, map_one] at this

include sm

theorem fn_eq (ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (g) : padicIntHom p O (ξ g).toAdd •
    (τ.twist (E := N.E) (a.tw τ.T χ) (x.sol.mat (frob τ.q.1) - 1).charpoly a.α g * a.tw τ.T' η g) = M.i (fn ξ ((tws M χ).comp (low on)) g) := by
  obtain ⟨ψ, c, e⟩ : ∃ ψ : τ.T'.LevelClassGroup →* R, IsCont N.E.Λ ψ ∧ ∀ g, ψ (τ.T'.toCl g) = M.i (chr M χ (a.r.φ (a.T.toCl g)) * M.ψ (a.lam (a.T.toCl g))).1 :=
    let ψ := ((chr M χ).comp a.r.φ.toMonoidHom * M.ψ.comp a.lam.toMonoidHom).comp (low on)
    ⟨M.i.toMonoidHom.comp ((Units.coeHom _).comp ψ), (cont_down N.E.Λ (GenericTwists.isCont_small (χ := ψ) fun _ => mul_sub_one_mem_ideal (small_character M sm _) (M.ψ_one _))).map
      (AlgHom.mk (R := N.E.Λ) M.i M.comm).toLinearMap, fun g => by rw [← low_toCl on]; rfl⟩
  rw [(τ.twist_eq_iff (χ := a.tw τ.T χ) (fun _ => sm _) (simple M on) ψ).2]
  · obtain ⟨g, rfl⟩ : ∃ h, τ.T'.toCl h = g := toCl_surjective _ _ g
    rw [e, tw_toCl (on.T.ge.trans τ.le'.le), ← M.η_eq, Algebra.smul_def, ← i_ofO M, map_padicIntHom₂ (ofO M), ← M.i.map_mul, ← M.i.map_mul, fn, MonoidHom.comp_apply, low_toCl,
      ← Units.val_mul, mul_right_comm, mul_assoc]; rfl
  refine ⟨c, fun g h => by rw [e, ← on.lam, h, map_one, mul_one, tw_toCl on.T.ge]; exact i_ofO M _, ?_⟩
  have l : a.lam (a.T.toCl a.g) = .ofAdd 1 := M.aim.lam
  rw [show ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = M.i (M.ψ (.ofAdd (if k.dual then 1 else -1))) by
    rw [e]; split_ifs <;> simp only [map_inv, on.cl, M.aim.φ, l, map_one, inv_one, one_mul, ofAdd_neg], RetractionPrimitivity.charpoly_sub_one, char_x M on]
  refine ⟨?_, (M.res_eq _).trans (congrArg Subtype.val M.ψ_res)⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, sub_add_cancel]; exact M.root

theorem fits_pt (jet : IsJet σ P i x η) (fit : τ.Fits (E := N.E) (a.tw τ.T χ) P.z a.α) : τ.Fits (E := N.E) (a.tw τ.T χ) x.pt a.α := by
  have : (RetractionPrimitivity.mx x.pt (frob τ.q.1)).charpoly.IsRoot a.α := by
    refine .of_map (f := algebraMap N.E.Λ N.E.κ) ?_ Subtype.val_injective
    rw [← Matrix.charpoly_map, RetractionPrimitivity.map_pointMatrix, ← funext x.res]
    exact (congrArg (fun X : Mat _ N.E.κ => X.charpoly.IsRoot _) (RetractionPrimitivity.map_pointMatrix x.f R.r.toRingHom _)).mp (simple_iff.1 (simple M on)).2.1
  rw [jet.pt] at this ⊢
  exact fits_sub (E := N.E) (χ := a.tw τ.T χ) (fun _ => sm _) N.fin (le_sup_left.trans P.flag) fit (by omega)
    (P.flag (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero _ rfl)))) this

theorem unit_lam (fit : τ.Fits (E := N.E) (a.tw τ.T χ) x.pt a.α) :
    IsUnit (integ (E := N.E) (M.i ∘ meas (MC.Xi D.B k.t (M.j.comp (L.CharacterCase.CharacterBoundary.unr σ.v.K)) M.y τ.T')) fun g => M.i (fn τ.lam ((tws M χ).comp (low on)) g)) := by
  let _ := (ofO M).toAlgebra
  let l := (AlgHom.mk (R := N.E.Λ) M.i M.comm).toLinearMap
  let y : Tay N.E M.B R := ⟨⟨M.i, i_ofO M⟩, ⟨M.res, fun c => Subtype.ext ((M.res_eq _).symm.trans ((congrArg R.r (M.comm _)).trans (Lat.r_const (E := N.E) _)))⟩,
    M.res_eq, _, Submodule.fg_range l, fun b => ⟨b, rfl⟩⟩
  rw [show M.j.comp _ = (algebraMap O M.B).comp k.j from M.j_eq]
  refine unit_jet (R' := N.E.pt) (χ := a.tw τ.T χ) (fun _ => sm _) y ⟨M.loc'.1⟩ ((small_y M).mono on.T.ge) M.y_eq (simple M on) R.r (fun g => ?_) fit.out.2
    ((cont_down N.E.Λ ((sm_tws_comp_low M on sm).cont τ.lam)).map l) fun g => .trans ?_ (congrArg R.r (fn_eq M on sm τ.lam g))
  · exact (RetractionPrimitivity.map_pointMatrix x.f R.r.toRingHom g).trans (congrArg (fun f : _ → N.E.κ => ((uP O D Empty _).map f).mat g) (funext x.res))
  · have (g : σ.𝒯.G) : R.r (η g) = 1 := by rw [← M.η_eq, M.res_eq, M.η_one]; rfl
    rw [← smul_mul_assoc, map_mul, show R.r (a.tw τ.T' η g) = 1 from this _, mul_one]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.KuriharaRatioDerivatives
