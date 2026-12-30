import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.IntegralModel
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.TeichmullerMaps
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.WittLaws
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.KanExtension
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
variable {p j : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J]
namespace IntegralLifts
open Witt (MeanSpace meanSpaceComplex)

theorem univ_of_isKan {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} {f} (h : IsKan u X Y f) (N : Cx p J) : SphereSpectrum.Pat.Univ u X Y N f := by
  obtain ⟨R, S, a, B, o, x, ha, hR, hS, c⟩ := h.ex
  refine ⟨R, S, a, ha, Null.zero.congr fun i y => by rw [c, sub_self], fun n g h => ?_, fun n G hG ⟨t, k, e⟩ => ?_⟩
  · obtain ⟨G, k, e⟩ := SphericalLifts.extend_nat ha hR hS h.1
    exact ⟨G, ⟨k, fun j y => sub_eq_zero.1 <| SphericalLifts.gen_ext' hS (fun j y => d (G j y) - G j (d y)) (fun _ _ _ => by simp only [SphericalLifts.nat_add k, map_add]; abel)
      (by simp [SphericalLifts.nat_map k, Cx.d_map]) (by simp [ha.comm, e, h.comm]) j y⟩, Null.zero.congr fun i y => by rw [e, sub_self]⟩
  · obtain ⟨T, k, e'⟩ := SphericalLifts.extend_nat ha hR hS k
    exact ⟨T, k, fun j y => sub_eq_zero.1 <| SphericalLifts.gen_ext' hS (fun j y => G j y - (d (T j y) + T j (d y)))
      (fun _ _ _ => by simp only [SphericalLifts.nat_add k, SphericalLifts.nat_add hG.1, map_add]; abel) (by simp [SphericalLifts.nat_map k, SphericalLifts.nat_map hG.1, Cx.d_map])
      (fun b => by simp only [ha.comm, e', ← e, sub_self]) j y⟩

variable [hp : Fact p.Prime]

theorem int_of_ext {Y N : Cx p J} {E : Cx (p ^ j) J} {r g} (b : GammaLift Y) (hr : SphereSpectrum.Pat.IsRed E N r) (hg : IsMap (𝟭 J) Y N 0 g)
    (h : ∀ {M : D (ZMod p) J}, ((cxD p J).obj Y ≅ M) → ∀ φ : M ⟶ ((cxD p J).obj N)⟦(1 : ℤ)⟧, φ = 0) : GammaIntegralModel b E N r g := by
  have u : Discrete Empty ⥤ J := Discrete.functor Empty.elim
  refine .rigidity_of_comap hr hg (.id (b.comap u)) (fun R S k hk _ => relativeObstructionVanishes_of_null hk (fun _ _ => ⟨_, .zero, Null.zero.congr fun i => i.as.elim⟩) fun f hf _ => ?_)
    ⟨isRed_comap hr u, ((comapF p u).map (complexHomMk hg)).2, fun _ _ _ _ _ => ⟨0, ⟨fun i => i.as.elim, fun {i} => i.as.elim⟩, fun i => i.as.elim⟩⟩
  let F : S.P ⟶ SphericalLifts.sh N := ⟨f, (SphericalLifts.isMap_comp (n := 0) hf (SphericalLifts.isMap_up N) :)⟩
  have e : (cxD p J).map F = (cxD p J).map (SphericalLifts.zero _ _) :=
    (cancel_mono (SphericalLifts.shIso N).hom).1 ((h (IsDiagramQuasiIso.iso ⟨S.isMap, S.qis⟩).symm _).trans (h (IsDiagramQuasiIso.iso ⟨S.isMap, S.qis⟩).symm _).symm)
  exact Null.congr (u := 𝟭 J) ((null_of_complexToDerived_map_eq S.free e).comp (n := -1) (SphericalLifts.isMap_dn N)) fun i x => sub_zero (f i x)

local instance mean_of_meanSpace (X : MeanSpace p) : Mean p X := ⟨X.mean, by
  obtain ⟨R, _, _, _, ι, h⟩ := X.emb
  exact ⟨R, _, ι, (isReduced_iff_pow_one_lt p hp.1.one_lt).2 fun x h => Witt.pow_inj p (by rw [h, zero_pow (NeZero.ne p)]), CharP.cast_eq_zero R p, h⟩⟩

theorem exists_wittDiagram (n : j ≠ 0) (G : J ⥤ MeanSpace p) : ∃ (E : Dg fun i => W p j (G.obj i)) (r : ∀ i, W p j (G.obj i) →+ G.obj i),
    (∀ i k (φ : i ⟶ k) a, E.map φ (W.of a) = W.of ((G.map φ).f a)) ∧ (∀ i a, r i (W.of a) = a) ∧ SphereSpectrum.Pat.IsRed (E.cx (p ^ j)) (meanSpaceComplex G) r := by
  have a (i k) (φ : i ⟶ k) : ∃ f : W p j (G.obj i) →+ W p j (G.obj k), ∀ a, f (W.of a) = W.of ((G.map φ).f a) :=
    W.exists_desc WittVectorSum.tors (G.map φ).f.toAddMonoidHom (G.map φ).comm _ W.of_add
  have b (i) : ∃ r : W p j (G.obj i) →+ G.obj i, ∀ a, r (W.of a) = a :=
    W.exists_desc (tors_of_char n) (.id _) .id id fun a b => (binom_char id a b).symm
  choose f a using a
  choose r b using b
  let _ := fun i => Witt.dg0 ((meanSpaceComplex G).M i)
  refine ⟨⟨f _ _, fun i => W.ext _ (.id _) fun x => ?_, fun φ ψ => W.ext _ ((f _ _ ψ).comp (f _ _ φ)) fun x => ?_⟩, r, a, b,
    ⟨fun i => ⟨fun k x m => ?_, fun _ => (r i).map_zero.symm⟩, fun {i k} φ => W.ext ((r k).comp (f _ _ φ)) ((G.map φ).f.toAddMonoidHom.comp (r i)) (by simp [a, b])⟩,
    fun i x => ⟨_, b i x⟩, fun i => W.ker _ (b i), fun i x z => ?_⟩
  · rw [a, G.map_id]; rfl
  · rw [AddMonoidHom.comp_apply, a, a, a, G.map_comp]; rfl
  · obtain rfl | rfl := Dg.mem_complex_degree_iff.1 m
    exacts [Witt.discrete_degreeZeroComplex _ i _, (bot_le (α := AddSubgroup ((meanSpaceComplex G).M i))) (r i).map_zero]
  · obtain ⟨R, _, _, _, ι, inj, h⟩ := (G.obj i).emb
    exact W.flat _ (b i) ι inj (fun v => eq_mean (h v)) x z _ le_rfl

theorem witt_lifts (n : j ≠ 0) (σ : ZMod (p ^ j) →+* ZMod p) {V T : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Mean p (V i)] [∀ i, Module (ZMod p) (V i)]
    [∀ i, AddCommGroup (T i)] (X : MeanDiagram p V) (Y : Dg T) (z : ∀ i (x : T i), p ^ j • x = 0) (τ : ∀ i, V i → T i) (ρ : ∀ i, T i →+ V i) (S : ∀ i, AddSubgroup (T i))
    (add : ∀ i a b, τ i (a + b) = binom p j a b (τ i)) (nat : ∀ {i k} (φ : i ⟶ k) a, τ k (X.map φ a) = Y.map φ (τ i a)) (sec : ∀ i a, ρ i (τ i a) = a)
    (mem : ∀ i a, τ i a ∈ S i) {A} (cell : Cellular A) {t} (ht : GSph (.self p A) (sphericalWittLift X.means) 0 t) :
    ∃ w : ∀ i, (stableChainComplex (p ^ j) A).M i →+ T i, (∀ {i k} (φ : i ⟶ k) y, w k ((stableChainComplex _ A).map φ y) = Y.map φ (w i y)) ∧ (∀ i y, w i (d y) = 0) ∧
      (∀ i n, ∀ y ∈ DifferentialGrading.X n, n = 0 ∨ w i y = 0) ∧ (∀ i y, w i y ∈ S i) ∧ ∀ i y, ρ i (w i y) = t i ((red σ A).f i y) := by
  obtain ⟨C, _, G, u, e, c, rig, s⟩ := isWitt_sphericalWittLift X.means
  obtain ⟨E, r, a, b, hr⟩ := exists_wittDiagram n G
  obtain ⟨g, cg, eg⟩ := (((int_of_ext c hr (.id _) fun e => Witt.Rigid.hom rig e (.refl _) 1 le_rfl).comap u).pre s).at σ cell ht
  let v (i) : G.obj (u.obj i) →+ V i := (e.inv.app i).f.toAddMonoidHom
  choose f h using fun i => W.exists_desc (z i) (v i) (e.inv.app i).comm (τ i) (add i)
  have fz {i x} (h : x = 0) : f i x = 0 := by rw [h, map_zero]
  refine ⟨fun i => (f i).comp (g.f i), fun {i k} φ y => (congrArg (f k) (g.nat φ y)).trans ?_, fun i y => fz (cg i y).symm,
    fun i n y m => ((Dg.mem_complex_degree_iff (X := E) (p := p ^ j)).1 (g.deg i m)).imp (by simp) fz, fun i y => WittVectorSum.mem ((S i).comap (f i)) (fun _ a _ => ?_) _, fun i y => ?_⟩
  · refine W.ext ((f k).comp (E.map (u.map φ))) ((Y.map φ).comp (f i)) (fun x => ?_) _
    simp only [AddMonoidHom.comp_apply, a, h, ← nat]
    exact congrArg (τ k) (Witt.MeanSpace.congr (e.inv.naturality φ) x)
  · exact Set.mem_of_eq_of_mem (s := (S i).carrier) (h i a) (mem _ _)
  · exact (W.ext ((ρ i).comp (f i)) ((v i).comp (r _)) (by simp [h, sec, b]) _).trans
      ((congrArg (v i) (eg i y)).trans (Witt.MeanSpace.congr (e.hom_inv_id_app i) _))

end IntegralLifts
end ArtinAllFields.GammaSpaceModel
