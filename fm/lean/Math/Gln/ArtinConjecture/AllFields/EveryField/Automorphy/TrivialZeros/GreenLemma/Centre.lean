import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Model
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.CentrePoint
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.CentreVanishing
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.WeightSum
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.CentreSelmerCondition
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {B : Bases O A} (σ : Site k u) (P : Pt S N B)
  {R : ArtinLocalAlgebra N.E.κ} {i : Fin D.N} {b : ℤ} {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ}
variable {σ P} [Fact (7 ≤ p)] (c : Test σ P i b) {f : MC.𝔸 N.Λ σ.𝒯.G →+* C} (M : Mod S x η a) {y : MatRep D.K.G (Fin (2 * D.b + 1)) N.Λ}
open Companions₂.CentreLocalConditions

variable (f) in
structure IsCentrePoint : Prop where
  bdd : ∃ M, ∀ a, ‖f a‖ ≤ M
  of : ∀ g, f (Iwasawa.of _ g) = c.γ.χ g
  const : ∀ a, f (algebraMap N.Λ _ a) = a.1

variable (R) in
theorem exists_isCentrePoint : ∃ f, IsCentrePoint c f ∧ ∀ o : Order (p := p) N R, o.ctr c = f.comp (MC.measureRingMap o.res) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine ⟨P.point.evHom c.γ.χ, ⟨(P.point.isPoint_evHom _).bdd, fun g => L.ev_of (p := p) P.ι g c.γ.χ, fun a => ?_⟩, fun _ => rfl⟩
  rw [IsScalarTower.algebraMap_apply N.Λ (𝕆 N.Λ)]
  exact (L.ev_algebraMap (p := p) P.ι _ c.γ.χ).trans (P.ι_eq a)

variable (k P y) in
def IsLiftOfPointRep : Prop := ∀ g, (y g).map Subtype.val = k.rep (mat P) g

theorem isA (jet : IsJet σ P i x η) : IsLiftOfPointRep k P (M.y.map M.res) := fun g => by
  have (g : D.K.G) : mat P g = (x.sol.mat g).map R.r.toRingHom := by
    rw [mat, Sol.mat, Sol.mat, map_toMat, map_toMat, ← jet.pt]
    exact congrArg₂ (fun t y => toMat t y) (funext fun _ => (x.res _).symm) (Matrix.ext fun _ _ => (x.res _).symm)
  trans ((M.y g).map M.i).map R.r
  · exact Matrix.ext fun _ _ => (M.res_eq _).symm
  simp only [M.y_eq, Kind.rep, this]; split_ifs <;> rfl

theorem Y_res (g) : M.Y.map M.res g = M.res (M.ψ (a.lam (a.T.toCl g))) • M.y.map M.res g := Matrix.ext fun i j => by
  change M.res (M.η' _ * M.ψ _ * M.y g i j) = _
  rw [map_mul, map_mul, M.η_one, one_mul]; rfl

theorem cpt_res : cpt (M.Y.map M.res) σ.v = cpt (M.y.map M.res) σ.v := DFunLike.ext _ _ fun g => (Y_res M (D.B.loc D.K.K σ.v.emb g)).trans <| by
  rw [M.aim.tame.triv (D.B.place σ.v.emb) (k.X.isLevel.2 (D.B.place_mem _)) _ (MC.Det.dec_mem g).1, map_one, Units.val_one, map_one, one_smul]; rfl

variable {c} {g : σ.v.K.fixingSubgroup}

theorem exists_off (hb : D.h 0 + 2 ≤ b) (h : IsCentrePoint c f) (e : IsLiftOfPointRep k P y) : ∃ g, Off (Companions₂.atU f) (MC.locTw σ.𝒯.π (cpt y σ.v)) g := by
  obtain ⟨w, d, ε, n⟩ := exists_inertia c.γ (c.np hb)
  refine ⟨_, ε, (congrArg (fun y : Mat _ C => (y - 1).det) (Matrix.ext fun i j => ?_)).trans_ne (det_ne σ P d ε n)⟩
  change f (Iwasawa.mapCoeff _ _ (MC.locTw σ.𝒯.π (cpt y σ.v) _ i j)) = _
  rw [Companions₂.CentreLocalConditions.loc_apply, map_mul, map_mul, Iwasawa.mapCoeff_of, Iwasawa.mapCoeff_algebraMap, h.of, ← IsScalarTower.algebraMap_apply, h.const, ← e]; rfl

theorem off_up (o : Off (Companions₂.atU f) (MC.locTw σ.𝒯.π (cpt (M.y.map M.res) σ.v)) g) : Off (Companions₂.atU (f.comp (MC.measureRingMap M.res))) (MC.locTw σ.𝒯.π (cpt M.Y σ.v)) g := by
  rw [← cpt_res, Companions₂.CentreLocalConditions.loc_map] at o
  rw [← atU_comp_mapCoeff]; exact o.comp

theorem loc (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) (jet : IsJet σ P i x η) :
    MC.Regular (Companions₂.atU (M.ctr c)) (MC.locTw σ.𝒯.π (cpt M.Y σ.v)) (fun g => padicIntHom p _ (MC.fixingCyclotomicCharacter g)) ∧
    ∃ d : Bool × MC.Half σ.v × Fin (2 * D.b + 1) → _, MC.IsCond (Companions₂.atU (M.ctr c)) (MC.locTw σ.𝒯.π (cpt M.Y σ.v)) d := by
  obtain ⟨f, h, e⟩ := exists_isCentrePoint R c
  obtain ⟨g, o⟩ := exists_off hb h (isA M jet)
  replace o := off_up M o
  obtain ⟨s, k⟩ := o.exists_cond (Bool × MC.Half σ.v × Fin (2 * D.b + 1)) (loc_cont M.small) (by rw [Fintype.card_prod, ← MC.card_half, Fintype.card_bool])
  rw [e]; exact ⟨o.regular, _, k⟩

theorem centre (h : IsCentrePoint c f) (e : IsLiftOfPointRep k P (M.y.map M.res)) (o : Off (Companions₂.atU (f.comp (MC.measureRingMap M.res))) (MC.locTw σ.𝒯.π (cpt M.Y σ.v)) g)
    (logCyclotomicExtension : ∀ g, σ.𝒯.d (a.r.φ (a.T.toCl g)) = Companions₂.logCyclotomicExtension σ.𝒯 (k.X ⊔ S) g) {d : MC.Conds D.B D.K _ C}
    (cond : ∀ v, MC.IsCond ((f.comp (MC.measureRingMap M.res)).comp (MC.inc _ _)) (cpt M.ρ v) (d v)) (xi : MC.xi ((f.comp (MC.measureRingMap M.res)).comp (MC.inc _ _)) M.ρ a.T d ≠ 0) :
    MC.GreenLemmaOverField.Centre M.ρ S a.T a.g ((f.comp (MC.measureRingMap M.res)).comp (MC.inc _ _)) d := by
  have const : (f.comp (MC.measureRingMap M.res)).comp (algebraMap M.B _) = (algebraMap N.Λ C).comp M.res := RingHom.ext fun _ => by
    simp only [RingHom.comp_apply, measureMap_algebraMap]; exact h.const _
  generalize f.comp (MC.measureRingMap M.res) = F at *
  choose t t0 et ht using rep_scalar (x := M.Y) a.r F
  replace et (g) : (M.ρ g).map (F.comp (MC.inc _ _)) = (t g * F (algebraMap M.B _ (M.ψ (a.lam (a.T.toCl g))))) • k.rep (mat P) g := by
    rw [et, ← F.comp_apply, const, mul_smul, ← e]
    exact congrArg (fun y : Mat _ N.Λ => t g • y.map Subtype.val) (Y_res M g)
  refine ⟨a.r.isRep M.small, le_sup_right.trans M.aim.deep.le, M.aim.ne, isReg a.r M.small o, cond, xi, ?_, ?_, M.aim.eps, ?_⟩
  · rw [eq_top_iff, ← span_rep k P, Submodule.span_le, Set.range_subset_iff]
    exact fun g => (Submodule.smul_mem_iff _ (mul_ne_zero (t0 g) (((M.ψ _).isUnit.map (algebraMap M.B _)).map F).ne_zero)).1 (Submodule.subset_span ⟨g, et g⟩)
  · obtain ⟨-, -, -, -, -, w, out, s, m, n⟩ := Companions₂.extendsLogCyclotomic_dee₂ (𝒯 := σ.𝒯) (S := k.X ⊔ S) D.fixed_K
    replace out : w ∉ S.set := fun m => out ((le_sup_right : S ≤ k.X ⊔ S) m)
    refine ⟨s, ⟨w, out, m⟩, _, (et s).trans (congrArg _ ?_), ht s ?_ _ (M.ψ_one _)⟩
    · rw [← e]; simp [M.isRep.unr s ⟨w, out, m⟩]
    rw [logCyclotomicExtension, S.has_ε s ((QuotientGroup.eq_one_iff _).1 ((cl_coe s).symm.trans (cl_eq_one_of_mem_I out m))), map_one]; exact n.symm
  rw [M.ρ_eq rfl, Matrix.map_map, ← RingHom.coe_comp, Matrix.charpoly_map, Polynomial.derivative_map, Polynomial.eval_one_map, RingHom.comp_assoc, inc_const, const]
  exact fun z => M.eigen.2 (Subtype.ext z)

theorem main (ok : Ok C k) (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) (jet : IsJet σ P i x η) :
    ∀ᶠ a in σ.aims S N, ∀ M : Mod S x η a, ∃ d : MC.Conds D.B D.K _ (MC.𝔸 M.B σ.𝒯.G),
    (∀ v ≠ σ.v, d v = (Companions₂.away k.t M.j M.Y).map (algebraMap _ _) v) ∧ MC.IsCycles (MC.inc _ _) M.ρ d ∧
    MC.GreenLemmaOverField.Centre M.ρ S a.T a.g ((M.ctr c).comp (MC.inc _ _)) (d.map (M.ctr c)) := by
  by_cases ex : ∃ y, IsLiftOfPointRep k P y ∧ ∀ T, k.X ⊔ S ≤ T → MC.Small T y
  swap
  · exact .of_forall fun a M => (ex ⟨_, isA M jet, fun T l => MC.Det.small_map M.res ⟨⟨M.isRep.1, M.isRep.cont,
      fun g ⟨w, n, m⟩ => M.isRep.unr g ⟨w, fun h => n (le_sup_right.trans l h), m⟩⟩, M.y_one, ok.tame.imp fun _ h => ⟨le_sup_left.trans l h.1, h.2⟩⟩⟩).elim
  obtain ⟨y, ey, sm⟩ := ex
  obtain ⟨f, h, e⟩ := exists_isCentrePoint R c
  obtain ⟨g, o⟩ := exists_off hb h ey
  obtain ⟨s, H⟩ := o.exists_cond (MC.Half σ.v × Fin (2 * D.b + 1)) (loc_cont (sm _ le_rfl)) (by rw [← MC.card_half]; omega)
  obtain ⟨j, ej, -⟩ := ok.wi σ.v
  have moves : ∃ γ, σ.𝒯.d γ = 1 ∧ ∀ n > 0, IsUnit (f (Iwasawa.of _ γ) ^ n - 1) := (c.γ.moves P.point (c.np hb)).imp fun γ k => ⟨k.1, fun n l => by
    let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
    have e : (c.γ.tay P.point (Iwasawa.of _ γ)).constantCoeff = c.γ.χ γ := (c.γ.jet_zero (Companions₂.Torus.holOn_ev P.point (Iwasawa.of _ γ))).trans (L.ev_of (p := p) P.ι γ c.γ.χ)
    simpa only [map_sub, map_pow, map_one, e, h.of] using (k.2 n l).map PowerSeries.constantCoeff⟩
  have often := Companions₂.often_xi' (X := wildLev D.K) k.t ((algebraMap O N.Λ).comp j) ⟨sm _ le_rfl, (k.X ⊔ S).isLevel.2, fun _ m => ok.fixed _ (k.X.isLevel.2 m), D.fixed_K⟩ ⟨o.regular, H, moves⟩
    (Field.toIsField _) (by
      rw [← span_rep k P]; congr 2; funext g; rw [← ey]; exact Matrix.ext fun _ _ => h.const _)
  refine eventually_bind.2 ((often.and Companions₂.eventually_deepLE_mods).mono fun T ⟨often, deep⟩ => eventually_bind.2 (often.mono fun r ne => ?_))
  refine eventually_iSup.2 fun lam => eventually_iSup.2 fun _ => eventually_map.2 (.filter_mono inf_le_left ?_)
  refine ((xi_near r.1 h.bdd (sm T deep.le) lam (fun i => nf ((MC.locTw σ.𝒯.π (cpt y σ.v)).map (Iwasawa.mapCoeff _ (algebraMap N.Λ (𝕆 N.Λ)))) g (s i))
    (fun _ => nf_map₂ ..) o H ne).comap _).mono fun z near M => ?_
  obtain rfl : M.y.map M.res = y := DFunLike.ext _ _ fun g => Matrix.map_injective Subtype.val_injective ((isA M jet g).trans (ey g).symm)
  replace near := near z.2 (h.const _) ((Units.map M.res.toMonoidHom).comp M.ψ) (fun a => by simpa using map_nonunit M.res _ (M.ψ_one a)) (by
    suffices k : (M.ψ (.ofAdd (if k.dual then 1 else -1))).1 - 1 ∣ M.ψ (.ofAdd 1) - 1 by
      have := map_dvd M.res k; rwa [map_sub, map_sub, M.ψ_res, map_one] at this
    split_ifs
    exacts [dvd_rfl, ⟨-M.ψ (.ofAdd 1), by simp [sub_mul]⟩]) _ (Y_res M) (cpt_res M)
  have o' := off_up M o
  rw [← cpt_res M] at o H near
  obtain ⟨d, a, b, cond, xi⟩ := exists_conds (j' := M.j) r.1 M.small M.res (fun a => by
    rw [← M.j.comp_apply, M.j_eq, ← ej]
    exact Subtype.ext ((M.res_eq _).symm.trans ((congrArg R.r ((M.comm _).trans (IsScalarTower.algebraMap_apply N.E.Λ N.E.κ R _))).trans (R.r.commutes _)))) o H near
  rw [e]
  exact ⟨d, a, b, centre M h ey o' r.2 cond xi⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.CentreSelmerCondition

namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
  {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ}
variable (ok : Ok C k) (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) (jet : IsJet σ P i x η)
include ok hb jet

theorem Mod.loc_centre (M : Mod S x η a) :
    MC.Regular (Companions₂.atU (M.ctr c)) (MC.locTw σ.𝒯.π (cpt M.Y σ.v)) (fun g => padicIntHom p _ (MC.fixingCyclotomicCharacter g)) ∧
    ∃ d : Bool × MC.Half σ.v × Fin (2 * D.b + 1) → _, MC.IsCond (Companions₂.atU (M.ctr c)) (MC.locTw σ.𝒯.π (cpt M.Y σ.v)) d :=
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩; CentreSelmerCondition.loc M c hb jet

theorem eventually_centre : ∀ᶠ a in σ.aims S N, ∀ M : Mod S x η a, ∃ d : MC.Conds D.B D.K _ (MC.𝔸 M.B σ.𝒯.G),
    (∀ v ≠ σ.v, d v = (Companions₂.away k.t M.j M.Y).map (algebraMap _ _) v) ∧ MC.IsCycles (MC.inc _ _) M.ρ d ∧
    Centre M.ρ S a.T a.g ((M.ctr c).comp (MC.inc _ _)) (d.map (M.ctr c)) :=
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩; CentreSelmerCondition.main ok c hb jet

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
