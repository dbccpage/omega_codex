import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.ZetaForm.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.ZetaForm.LocalToGlobal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TestClassLinearForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaloisDataExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Zeta
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)

theorem CharacterZetaForm.scale_mem {F M : Type} [CommRing F] [AddCommGroup M] [Module F M] {S : Submodule F M} {x y y' : M} {c d : F}
    (h : x - d • y ∈ S) (e : y' = c • y) : c • x - d • y' ∈ S := by rw [e, smul_comm d, ← smul_sub]; exact S.smul_mem _ h

variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

variable (P T) in
def Places.Retracts : Prop := ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (f : ∀ v, P.G v →ₜ* G),
  ∃ r : Cl K.toSubgroup T →ₜ* G, ∀ v g, r (toCl _ T (P.loc v g)) = f v g

theorem CharacterZetaForm.dvd_den {ι A : Type} [Fintype ι] [CommRing A] (d : ι → A) (j : ι) (N : ι → ℕ) : (∏ i, d i ^ N i) * d j ∣ (∏ j, d j) ^ (∑ i, N i + 1 + 1) := by
  rw [pow_succ]; exact mul_dvd_mul (Zeta.Flip.Join.dvd_den d id N) (Finset.dvd_prod_of_mem d (Finset.mem_univ _))

theorem CharacterZetaForm.vec_zero (L : Zeta.Flip.Leg p) (χ k) : L.vec z χ k 0 = L.G.bracket z (Rec.emb L.K ∘ L.s) L.v (Rec.onUnits (Rec.smooth (χ.on L.A.art) k)) k := by
  rw [Zeta.Flip.Leg.vec, zpow_zero, map_one, one_smul, L.G.act_one]; try rfl

set_option maxHeartbeats 600000 in
open Iwasawa ArtinSoluble.C.Zeta.Flip in
theorem Places.Legs.HasVectors.hasForm {L : P.Legs t} {E : PField p} [FiniteDimensional ℚ_[p] E] (h : L.HasVectors z u E) (hK : Ground B K)
    (le : ∀ v, P.F v ≤ E) (hW : Big E W) (a b) : ∃ N > 0, ∀ ω T, IsBranch ω → IsLevel K T → P.Retracts T → Z.UnrOut T ω →
    P.HasForm W T z t u ω (P.den W T a b ^ N) := by
  obtain ⟨v₀, -⟩ := P.reps.surj _ (B.toZ.place_mem 1)
  have rk : ∀ v, Module.finrank ℚ_[p] (P.F v) = 2 * P.a v := fun v => by simpa using (Fintype.card_of_bijective (P.list v).bij).symm
  choose d₀ h₀ using fun v => exists_isDet₀ (L.A v) (rk v)
  choose _ _ _ _ ind _ using L.ind
  choose N n H α coc fam rel using fun v => exists_linear (L.A v) B.seven_le (P.list v) (h₀ v) z (L.U v) t (L.base v) (ind v) ((L.A v).gal (a v)) ((L.A v).gal (b v))
  refine ⟨∑ v, N v + 1 + 1, Nat.succ_pos _, fun ω T hω hT hr un d hd => ?_⟩
  have : IsFiniteZpModule p (Cl K.toSubgroup T) := ArtinSoluble.C.Lev.zpFinite hT.toIsPrimeSet
  have : ∀ v, ∃ inc : L.𝒢 v →ₜ* Cl K.toSubgroup T, ∀ s, inc ((L.A v).gal s) = toCl _ T (P.loc v s) := fun v =>
    ((L.A v).gal_univ _ ((toCl K.toSubgroup T).comp (P.loc v))).imp fun _ => DFunLike.congr_fun
  choose inc hi using this
  choose ret hret using fun v => hr (L.𝒢 v) (Pi.mulSingle v (L.A v).gal)
  obtain ⟨θ, hθ⟩ := CharacterZetaForm.exists_theta h hK hW (fun v => Join.completedUnramifiedIntegers_mono (le v)) hω hT un (a v₀) (b v₀) hi ret
    (fun v => (L.A v).gal_surj.forall.2 fun s => by rw [hi, hret, Pi.mulSingle_eq_same])
    (fun v w n => (L.A w).gal_surj.forall.2 fun s => by rw [hi, hret, Pi.mulSingle_eq_of_ne n.symm]; rfl) fam
  choose γ _ hγ using fun v => CharacterZetaForm.exists_factor (inc v) hT (hi v) hd (h₀ v)
  let D := fun v => CharacterZetaForm.den T W (P.loc v (a v)) (P.loc v (b v))
  obtain ⟨q, hq⟩ := CharacterZetaForm.dvd_den D v₀ N
  have coc' := fun v l j => (CharacterZetaForm.mem_cocycleFam_ofChar_iff _ _).1 (coc v l j)
  obtain ⟨F, hF, vF⟩ := CharacterZetaForm.exists_form (P := P) (fun l => q * (θ l * ∏ v, γ v)) (fun l v j g => Join.lam p W (inc v) (H v (l v) j g))
    (fun l v j x y => by rw [(coc' v _ j).1, map_add, map_mul, ← hi, ← Join.lam_of (p := p)]; rfl) fun l v j => (coc' v _ j).2.localHom _
  rw [show P.den W T a b = ∏ v, D v from rfl]
  refine ⟨F, hF, fun χ ψ k S ψ' c hχ eψ cr sq hc d0 => ?_⟩
  obtain ⟨φ, eφ⟩ := PointsOnArcs.descend hχ
  have loc : ∀ v s, φ.comp (inc v) ((L.A v).gal s) = χ (P.loc v s) := fun v s => (congrArg φ (hi v s)).trans (eφ _)
  have up : ∀ v s, (Mix.up χ (P.loc v s) : 𝕌 p) = algebraMap ℂ_[p] _ (Rec.Char.toC (φ.comp (inc v)) ((L.A v).gal s)) := fun v s =>
    (congrArg (fun x : (Qp p)ˣ => Mix.emb x.1) (loc v s)).symm
  choose l hl lk _ using fun v => CharacterZetaForm.exists_critical_weights hK ((crit_iff hK hT hω un eψ).2 ⟨hχ, cr, _, _, sq⟩) (loc v)
  have D0 : ∀ v, Mix.ev T W χ (D v) ≠ 0 := fun v e => d0 (by rw [map_pow, map_prod, Finset.prod_eq_zero (Finset.mem_univ v) e, zero_pow (Nat.succ_ne_zero _)])
  have ed : ∀ v, Mix.ev T W χ (D v) = algebraMap ℂ_[p] _ ((Rec.Char.toC (φ.comp (inc v)) ((L.A v).gal (a v)) - 1) *
      (Rec.Char.toC (φ.comp (inc v)) ((L.A v).gal (b v)) - (L.A v).eps.toC ((L.A v).gal (b v)))) := fun v => by
    simp only [D, CharacterZetaForm.den, map_mul, map_sub, map_one, hχ.ev_of hT, up]
    rw [AlgHom.commutes, Mix.Coef.zp, Join.eps_toC_gal B.toZ 1 (L := L.leg v), P.coe_loc, B.dec_apply, map_mul, map_mul, map_inv, inv_mul_cancel_comm, B.dec₀_eq]; rfl
  have ne := fun v => (mul_ne_zero_iff.1 ((map_ne_zero _).1 ((ed v).symm.trans_ne (D0 v)))).imp sub_ne_zero.1 sub_ne_zero.1
  choose e he dag using hc
  replace he : ∀ v i, Rec.IsExp (P.F v) z ((L.A v).toGal (φ.comp (inc v))) (P.s v t i) (l v (Rec.emb _ (P.s v t i))) (e v i) := fun v i => by
    rw [lk]
    refine (congrArg (Rec.IsExp _ z · _ _ _) (funext fun s => ?_)).mp (he v i)
    rw [Rec.Ab.toGal]; split_ifs with m
    · rw [loc, show Lines.inK K.toSubgroup (B.dec (P.g v) s) = P.loc v ⟨s, m⟩ from dif_pos ((P.fld v s).1 m)]
    · rw [show Lines.inK K.toSubgroup (B.dec (P.g v) s) = 1 from dif_neg (mt (P.fld v s).2 m), map_one]; rfl
  choose w hw rel using fun v => rel v (φ.comp (inc v)) (l v) (e v)
    (fun e => (ne v).1 ((congrArg (fun x : (Qp p)ˣ => algebraMap _ ℂ_[p] x.1) e).trans (map_one _)))
    (fun e => (ne v).2 (congrArg (fun x : (Qp p)ˣ => algebraMap _ ℂ_[p] x.1) e)) (hl v).1 (he v)
  obtain ⟨y, lim, eq⟩ := hθ hχ eψ cr sq eφ (D0 v₀) l w (fun v => ∏ i, ((k (P.emb t ⟨v, i⟩) - 1).toNat.factorial : ℂ_[p])) _ hl
    fun v => by
      have neg (i) : l v (Rec.emb (P.F v) (P.s v (!t) i)) ≤ 0 := not_lt.1 fun h =>
        let ⟨j, e⟩ := ((hl v).2 _).1 h; Sum.inl_ne_inr ((CocycleWedge.list_bij (P.list v) t).1 (a₁ := .inl j) (a₂ := .inr i) e)
      rw [CharacterZetaForm.vec_zero]; simp only [← lk]
      exact CharacterZetaForm.scale_mem (rel v) (bracket_eq_F (P.list v) z t (L.G v) (L.x v) _ neg)
  have det : ∀ v m, Mix.ev T W χ (γ v) * (Matrix.of fun i j => Gal.val (c v i) fun g => Mix.ev T W χ (Join.lam p W (inc v) (H v m j g))).det =
      algebraMap ℂ_[p] _ (w v m) := fun v m => by
    choose X hX eX using fun j => CharacterZetaForm.exists_cocycle W (inc v) hT hχ eφ (coc v m j)
    have dg := dag v
    have wd := hw v m
    simp only [up, Function.comp_def, hγ, map_mul, CharacterZetaForm.ev_lam (inc v) hT hχ eφ, ← eX] at dg wd ⊢
    exact ((isDagger_iff (h₀ v) (rk v) (algebraMap ℂ_[p] (𝕌 p)) _ ⟨fun e => (ne v).1 (by rw [e]; exact map_one (algebraMap (Qp p) ℂ_[p])), fun e => (ne v).2 (by rw [e])⟩
      fun i => (he v i).isCocycle).1 dg).2 X _ hX wd
  refine (congrArg (Ultra.HasLim _) ((div_eq_iff d0).2 ?_)).mpr lim
  simp only [map_prod, map_pow, ← ed, map_natCast] at eq
  rw [hq, vF, Places.weightFactorialProduct, Fintype.prod_sigma]
  simp only [map_mul, map_prod, map_pow, mul_assoc, ← Finset.prod_mul_distrib, det, ← Finset.mul_sum, Nat.cast_prod]
  linear_combination Mix.ev T W χ q * eq

end ArtinSoluble.L.CharacterCase
