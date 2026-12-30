import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.AlgebraicForm
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Sections
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.KuriharaRatio
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}

local instance isCNL_iwasawaAlgebra₃ {Λ G : Type} [CommRing Λ] [CA.IsCNL Λ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p Λ] : CA.IsCNL (MC.𝕀 Λ G) := {}

namespace GreenLemma
open MC.GreenLemmaOverField

theorem conds_map {ι A₁ A₂ A₃ : Type} [CommRing A₁] [CommRing A₂] [CommRing A₃] (f : A₁ →+* A₂) (g : A₂ →+* A₃) {h : A₁ →+* A₃} (e : ∀ a, g (f a) = h a)
    {G : Type} (c : MC.Form G ι A₁) : (c.map f).map g = c.map h := Finsupp.ext fun _ => e _

theorem cycles_map {ι Λ A₁ A₂ : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing A₁] [CommRing A₂] {f : Λ →+* A₁} {ρ : MatRep D.K.G ι Λ}
    {c : MC.Conds D.B D.K ι A₁} (h : MC.IsCycles f ρ c) (g : A₁ →+* A₂) : MC.IsCycles (g.comp f) ρ (c.map g) := by
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  exact fun v i => CramerClasses.cycle_of fun l => (MC.Det.map_val (c v i) g _).symm.trans ((congrArg _ (CramerClasses.of_cycle h i l)).trans (map_zero _))

variable {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ} {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ} {M : Mod S x η a} (m : M.Pos)

theorem Mod.Pos.comp_of : ((M.toQ σ).comp m.edge).comp (An.Two.of _ _) = (algebraMap _ (M.Q σ)).comp (MC.inc M.B σ.𝒯.G) :=
  RingHom.ext fun z => congrArg (M.toQ σ) (m.edge_of z)

theorem inc_alg {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] (s : Λ) : MC.inc Λ σ.𝒯.G (algebraMap _ _ s) = algebraMap _ _ s := by
  rw [IsScalarTower.algebraMap_apply Λ (PowerSeries Λ), IsScalarTower.algebraMap_apply Λ (𝕆 Λ) (MC.𝔸 Λ σ.𝒯.G)]
  exact Iwasawa.mapCoeff_algebraMap ..

theorem padicInt_ringHom_ne_zero {Λ : Type} [Field Λ] [CharZero Λ] (f : ℤ_[p] →+* Λ) {z} (h : z ≠ 0) : f z ≠ 0 := by
  rw [PadicInt.unitCoeff_spec h, map_mul]; exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (by simp [NeZero.ne p])

theorem Mod.Pos.good (ok : Ok C k) (c : Test σ P i b) (jet : IsJet σ P i x η) {τ : Line k S} (hτ : a.MatchesLineData τ) (fit : a.Fits P τ 0) (adm : Adm S a.T a.g τ.q.1)
    (h : OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) (a.Γ τ x η)) : ∃ e ℓ w, (M.ρ (frob τ.q.1)).map (MC.inc M.B σ.𝒯.G) *ᵥ e = e ∧ ℓ ᵥ* (M.ρ (frob τ.q.1)).map (MC.inc M.B σ.𝒯.G) = ℓ ∧
      M.ctr c (ℓ ⬝ᵥ e) ≠ 0 ∧ IsGreen M.ρ a.T τ.q.1 ((algebraMap _ (M.Q σ)).comp (MC.inc M.B σ.𝒯.G)) (m.conds.map ((M.toQ σ).comp m.edge)) (algebraMap _ (M.Q σ) ∘ e) w ∧
      (algebraMap _ (M.Q σ) ∘ ℓ) ⬝ᵥ w ∈ M.good 𝔈 c := by
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  obtain ⟨e, ℓ, he, hℓ, ne⟩ := M.exists_vec adm
  obtain ⟨n, w, g⟩ := exists_green (a.r.isRep M.small) M.aim.ne (M.cycles m) adm.deep adm.out (e := algebraMap M.B _ ∘ e) <| by
    rw [← Mod.ρ, M.ρ_eq adm.cl]; funext j; exact ((algebraMap M.B (An.Two σ.𝒯.E M.B)).map_mulVec _ e j).symm.trans (by rw [he]; rfl)
  have un := (m.isUnit_xi jet hτ fit).pow n
  rw [← map_pow, ← map_pow] at un
  generalize MC.xi (An.Two.of _ _) M.ρ a.T m.conds ^ n = s at g un
  have alg (z : M.B) : M.toQ σ (m.edge (algebraMap _ _ z)) = algebraMap (MC.𝔸 M.B σ.𝒯.G) _ (algebraMap _ _ z) := by
    rw [← inc_alg]; exact RingHom.congr_fun m.comp_of (algebraMap _ _ z)
  have ne' : M.ctr c (algebraMap _ _ (ℓ ⬝ᵥ e)) ≠ 0 := by rw [M.ctr_algebraMap_eq_res]; exact fun h => ne (Subtype.ext h)
  obtain ⟨t, ht, eq⟩ := M.exists_good c m.toMaps ok h (by rw [Algebra.smul_def, map_mul, map_mul, alg]; exact (M.isUnit_of_ctr_ne_zero c ne').mul un)
    (m.ratio jet hτ fit he hℓ ne un g)
  have ξ0 := padicInt_ringHom_ne_zero ((M.ctr c).comp ((algebraMap M.B _).comp (padicIntHom p M.B))) (z := (τ.ξ (τ.T'.toCl (tau τ.q.1))).toAdd) τ.ξ_tau
  simp only [RingHom.comp_apply] at ξ0
  simp only [Algebra.smul_def, map_mul, map_sub, map_sum, alg] at eq
  generalize padicIntHom p M.B (τ.ξ (τ.T'.toCl (tau τ.q.1))).toAdd = ξ at eq ξ0
  generalize padicIntHom p M.B (τ.ξ (τ.T'.toCl (frob τ.q.1))).toAdd = φ at eq
  obtain ⟨v, hv⟩ := un.exists_left_inv
  rw [M.ρ_eq adm.cl, Matrix.map_map, show MC.inc M.B σ.𝒯.G ∘ algebraMap M.B _ = algebraMap _ _ from funext inc_alg]
  generalize algebraMap M.B (MC.𝔸 M.B σ.𝒯.G) = j at *
  refine ⟨j ∘ e, j ∘ (ξ • ℓ), v • (M.toQ σ).comp m.edge ∘ w, funext fun _ => by rw [← j.map_mulVec, he]; rfl,
    funext fun _ => by rw [← j.map_vecMul, Matrix.smul_vecMul, hℓ]; rfl, ?_, ?_, ?_⟩
  · rw [← j.map_dotProduct, smul_dotProduct, smul_eq_mul, map_mul, map_mul]; exact mul_ne_zero ξ0 ne'
  · have := (g.map ((M.toQ σ).comp m.edge)).smul v
    rwa [m.comp_of, show v • (M.toQ σ).comp m.edge ∘ (s • algebraMap M.B _ ∘ e) = algebraMap _ (M.Q σ) ∘ j ∘ e from funext fun _ => by
      simp only [Pi.smul_apply, Function.comp_apply, RingHom.comp_apply, smul_eq_mul, map_mul, alg, ← mul_assoc, hv, one_mul]] at this
  · refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (j (ℓ ⬝ᵥ e)) (Submodule.sub_mem _ (Submodule.smul_mem _ (j φ) (M.one_mem c)) ht))
    rw [Algebra.smul_def (j _), Algebra.smul_def (j _), dotProduct_smul]
    generalize algebraMap _ (M.Q σ) (j (ℓ ⬝ᵥ e)) = d at eq
    simp only [dotProduct, Pi.smul_apply, Function.comp_apply, RingHom.comp_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    linear_combination v * eq + d * (algebraMap _ (M.Q σ) (j φ) - t) * hv

end GreenLemma

theorem green (ok : Ok C k) {σ : Site k u} {P : Pt S N B} {i b} (c : Test σ P i b) (hb : D.h 0 + 2 ≤ b) {x : Tay N.E _ R} {η} (jet : IsJet σ P i x η) :
    ∀ᶠ a in σ.aims S N, a.Via P → (∀ τ : Line k S, a.MatchesLineData τ → OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) (a.Γ τ x η)) → c.PosGood 𝔈 (σ.rep x η) := by
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  filter_upwards [GreenLemma.eventually_isJetTarget S N σ, GreenLemma.eventually_line S N σ, GreenLemma.eventually_centre ok c hb jet, fits ok σ P 0] with a aim ⟨⟨q, adm⟩, line⟩ cen fit via h
  obtain ⟨M⟩ := GreenLemma.nonempty_mod ok jet aim via
  obtain ⟨m⟩ := M.nonempty_pos
  obtain ⟨d, off, cyc, cen⟩ := cen M
  obtain ⟨τ, hτ, -⟩ := line q adm
  have un := m.isUnit_xi jet hτ (fit via τ hτ)
  rw [← RingHom.comp_apply, MC.map_xi, m.comp_of] at un
  have := cen.span ?_ cyc (fun _ => M.isUnit_of_ctr_ne_zero c) σ.v (fun v ne => ?_) (m.comp_of ▸ GreenLemma.cycles_map (M.cycles m) ((M.toQ σ).comp m.edge)) un (M.good 𝔈 c) (M.one_mem c) ?_
  · simp only [MC.Conds.map, GreenLemma.Mod.Pos.conds, Function.update_self,
      GreenLemma.conds_map m.here ((M.toQ σ).comp m.edge) (h := (M.toQ σ).comp (σ.𝒯.E.spec (algebraMap M.B (𝕆 M.B)))) fun z => congrArg (M.toQ σ) (m.edge_here σ.𝒯.ℓ_eq z)] at this
    exact this.elim (m.posGood ok c hb jet)
  · rw [M.ρ_eq rfl, Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_one_map, Polynomial.eval_one_map, M.eigen.1, map_zero, map_zero]
  · funext l
    simp only [MC.Conds.map, GreenLemma.Mod.Pos.conds, Function.update_of_ne ne, off v ne]
    exact Finsupp.ext fun _ => congrArg (M.toQ σ) (m.edge_away σ.𝒯.ℓ_eq _)
  · intro q adm
    obtain ⟨τ, hτ, rfl⟩ := line q adm
    exact m.good ok c jet hτ (fit via τ hτ) adm (h τ hτ)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
