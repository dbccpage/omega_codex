import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.UniversalEdge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOneDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeFormExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor.StandardFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
noncomputable section
namespace ArtinSoluble.L.Fam
open C CharacterCase
variable {p : ℕ} [hp : Fact p.Prime] (B : Base p) (K : LimitField p) [B.Over K.toSubgroup] (𝒞 : Coef p)

theorem RankOneConditions.unr_mem (a : Blk.Unr p) : algebraMap (PadicAlgCl p) ℂ_[p] a ∈ 𝒞.Br := by
  refine Subring.closure_le (t := 𝒞.Br.comap (algebraMap (PadicAlgCl p) ℂ_[p])).2 ?_ (Algebra.mem_adjoin_iff.1 a.2)
  rintro x (⟨a, rfl⟩ | ⟨n, n0, e⟩)
  · exact Coef.Oc_le_Br ((𝒞.mem_integersInComplexPadic _).2 ⟨algebraMap ℚ_[p] _ a, (norm_algebraMap' (PadicAlgCl p) (a : ℚ_[p])).trans_le a.2, rfl⟩)
  obtain rfl | ne := eq_or_ne x 0
  · exact zero_mem _
  obtain ⟨m, h⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ n))
  rw [h, pow_succ, mul_eq_right₀ ne] at e
  exact Coef.Wr_le_unramifiedCompositumRing (subset_closure (Subring.subset_closure ⟨m, fun d => hp.out.not_dvd_one ((Nat.dvd_add_right d).1 (h ▸ dvd_pow_self p n0.ne')),
    by rw [← map_pow, e, map_one]⟩))

structure RankOneConditions : Type 1 where
  Fr : ∀ v : B.PrimesAboveP K, Blk.Frame v.K
  D : ∀ v, Blk.Bd (Fr v)
  j : Blk.Unr p →+* 𝒞.WW
  coe_j : ∀ a, (j a : Ultra ℂ_[p]) = algebraMap ℂ_[p] _ (a : PadicAlgCl p)
  H : ∀ v (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : K.toSubgroup →ₜ* G) [B.HasEll π], Halves (D v) (B.edge π) (π.comp (B.loc K v.emb)) j
  map_c : ∀ v (G G' : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
    π π' [B.HasEll π] [B.HasEll π'] φ (h : (B.edge π).IsHom (B.edge π') φ), (∀ g, φ (π g) = π' g) →
    ∀ σ s, Edge.map h (.id _) ((H v G π).c σ s) = (H v G' π').c σ s
  e : ∀ t, Fin (K.toSubgroup.index / 2) ≃ Σ v : B.PrimesAboveP K, cmType v.K t

namespace RankOneConditions
variable {G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']

theorem card (t) : Fintype.card (Σ v : B.PrimesAboveP K, cmType v.K t) = K.toSubgroup.index / 2 := by
  obtain ⟨e, -⟩ := B.exists_embEquiv K
  rw [Subgroup.index, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
  refine (Nat.div_eq_of_eq_mul_left two_pos ?_).symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : Fintype.card (Emb p v.K) = ∑ t, (cmType v.K t).card := Finset.card_eq_sum_card_fiberwise (f := side) fun _ _ => Finset.mem_univ _
  simp [this, Multivectors.AnalyticCoordinates.card_cmType, mul_comm]

variable {K} (π : K.toSubgroup →ₜ* G) [B.HasEll π]

theorem isLocal [IsIso B] (g) : Blk.IsLocal (B.edge π) (onUnits (π.comp (B.loc K g))) := ⟨B.sign g, fun u h =>
  have : IsUltrametricDist (B.fld K g) := .of_normedAlgebra ℚ_[p]
  have h := Pow.norm_of_sub_one h
  ⟨(Scal.site B π g).mem u h, (Scal.ell_comp B _ _ u h).trans (by simp [Vec.logNorm, Units.smul_def])⟩⟩

theorem exists_root (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (g) : ∃ ζ : B.fld K g, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  refine ⟨⟨ζ, fun s => ?_⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  obtain ⟨c, e⟩ := mu (B.dec g s) s.2
  rw [B.eps_dec, sub_eq_iff_eq_add] at e
  refine (cyclotomicCharacter.spec p (n := 1) s.1.toRingEquiv ζ (by simpa using h.1)).trans ?_
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  rw [e, map_add, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff p _).2 (pow_one p).dvd, zero_mul, zero_add, map_one, ZMod.val_one, pow_one]

theorem exists_halves [IsIso B] (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) {g} {Fr : Blk.Frame (B.fld K g)} (D : Blk.Bd Fr) {Λ F : Type} [CommRing Λ] [CA.IsCNL Λ]
    [PComplete p Λ] (j : Blk.Unr p →+* Λ) [NormedField F] [NormedAlgebra ℂ_[p] F] [CompleteSpace F] [IsUltrametricDist F] {ι : Λ →+* F} (pt : IsPoint ι)
    (inj : Function.Injective ι) (hj : ∀ a, ι (j a) = algebraMap ℂ_[p] F (a : PadicAlgCl p)) :
    ∃ H : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : K.toSubgroup →ₜ* G) [B.HasEll π], Halves D (B.edge π) (π.comp (B.loc K g)) j,
    ∀ (G G' : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
      π π' [B.HasEll π] [B.HasEll π'] φ (h : (B.edge π).IsHom (B.edge π') φ), (∀ g, φ (π g) = π' g) →
      ∀ σ s, Edge.map h (.id _) ((H G π).c σ s) = (H G' π').c σ s := by
  have odd : p ≠ 2 := by have := B.seven_le; omega
  have : Fact (IsLevel K.toSubgroup (pPlaces p)) := ⟨isLevel_pPlaces _⟩
  obtain ⟨𝒢, _, _, _, E, gal, sur, loc, univ⟩ := HalfMap.exists_univ odd (exists_root B mu g) (isLocal B (toCl K.toSubgroup (pPlaces p)) g)
  obtain ⟨H₀⟩ := nonempty_halves odd D loc j pt inj hj
  have (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : K.toSubgroup →ₜ* G) [B.HasEll π] :
      ∃ (φ : _) (h : E.IsHom (B.edge π) φ) (H : Halves D (B.edge π) (π.comp (B.loc K g)) j), (∀ s, φ (gal s) = π (B.loc K g s)) ∧
        ∀ σ s, H.c σ s = Edge.map h (.id _) (H₀.c σ s) := by
    obtain ⟨φ, h, e⟩ := univ G _ _ (isLocal B π g)
    obtain ⟨H, k⟩ := HalfMap.exists_push H₀ h (.id _) e
    exact ⟨φ, h, H, DFunLike.congr_fun e, fun σ => DFunLike.congr_fun (k σ)⟩
  choose ψ hom H e c using this
  refine ⟨H, fun G G' _ _ _ _ _ _ π π' _ _ φ h k σ s => ?_⟩
  have eq : φ.comp (ψ G π) = ψ G' π' := ContinuousMonoidHom.ext (sur.forall.2 fun s => (congrArg φ (e ..)).trans (by rw [e, k]))
  rw [c, c, Edge.map_map _ _ _ _ (h.comp (hom G π))]
  simp only [eq, RingHom.id_comp]

theorem exists_of [IsIso B] (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (Fr : ∀ v : B.PrimesAboveP K, Blk.Frame v.K) (D : ∀ v, Blk.Bd (Fr v)) :
    ∃ Y : RankOneConditions B K 𝒞, Y.Fr = Fr ∧ HEq Y.D D := by
  have : CA.IsCNL 𝒞.WW := {}
  obtain ⟨j, hj⟩ : ∃ j : Blk.Unr p →+* 𝒞.WW, ∀ a, (j a : Ultra ℂ_[p]) = algebraMap ℂ_[p] _ (a : PadicAlgCl p) :=
    ⟨((algebraMap ℂ_[p] (Ultra ℂ_[p])).comp ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (Blk.Unr p).subtype)).codRestrict _
      fun a => 𝒞.mem_ultralimitRing.2 ⟨_, fun _ => unr_mem 𝒞 a, .const _⟩, fun _ => rfl⟩
  choose H h using fun v => exists_halves B mu (D v) j 𝒞.isPoint_ultralimitRing Subtype.val_injective hj
  exact ⟨⟨Fr, D, j, hj, H, h, fun t => (Fintype.equivFinOfCardEq (card B K t)).symm⟩, rfl, .rfl⟩

theorem nonempty [IsIso B] (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) : Nonempty (RankOneConditions B K 𝒞) :=
  have odd : p ≠ 2 := by have := B.seven_le; omega
  (exists_of B 𝒞 mu (fun _ => (Blk.nonempty_frame _ odd).some) fun _ => (Blk.nonempty_bd odd _).some).nonempty

variable {S T : Set (Place p)} [hS : Fact (IsLevel K.toSubgroup S)] [Fact (IsLevel K.toSubgroup T)]

include B in
theorem defect {z} (hz : z ∈ S \ pPlaces p) : Gal.Defect K S (S \ pPlaces p) z (K.toSubgroup.index / 2) :=
  ⟨fun g m => B.complexConjugation_notMem_E₀ (by simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index_E₀).conj_mem' _ (Base.Over.le_E₀ m) g), hS.1,
    fun g m w h => ⟨hS.1.1.1 g m w h.1, by simpa [pPlaces] using h.2⟩, fun _ h => h.1, hz, 0, Fin.elim0, ⟨nofun, fun _ h => (h.1.2 h.2).elim, nofun⟩, by simp⟩

theorem isRep (A : Type) [CommRing A] [CA.IsCNL A] [PComplete p A] {s : K.toSubgroup →* ℤˣ} (c : Continuous s) (un : Z.UnrOut S s) :
    (MatRep.ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp s * universalChar A K.toSubgroup S)).IsRep (Iwasawa A (Cl K.toSubgroup S)) S := by
  have : CA.IsCNL (Iwasawa A (Cl K.toSubgroup S)) := {}
  convert (isRep_universalChar A hS.1).twist (χ := (Units.map (Int.castRingHom (Iwasawa A (Cl K.toSubgroup S))).toMonoidHom).comp s)
    (.of_isLocallyConstant (((IsLocallyConstant.iff_continuous _).2 c).comp fun u => ((u : ℤ) : Iwasawa A (Cl K.toSubgroup S))))
    fun g ⟨w, hw, hg⟩ => by simp [un w hw g hg] using 1
  exact MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp

variable {B 𝒞} (Y : RankOneConditions B K 𝒞)

def cond (t : Bool) (i : Fin (K.toSubgroup.index / 2)) : 𝔾 p →₀ (B.edge π).𝔸 𝒞.WW :=
  ((Y.H (Y.e (!t) i).1 G π).c (Y.e (!t) i).2.1).mapDomain fun s => B.dec (Y.e (!t) i).1.emb s.1

variable {π}

theorem map_cond {π' : K.toSubgroup →ₜ* G'} [B.HasEll π'] {φ} (h : (B.edge π).IsHom (B.edge π') φ) (e : ∀ g, φ (π g) = π' g) (t i g) :
    Edge.map h (.id _) (Y.cond π t i g) = Y.cond π' t i g := by
  have {X R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (d : X → 𝔾 p) {c : X →₀ R} {c' : X →₀ R'} (k : ∀ s, f (c s) = c' s) :
      f (c.mapDomain d g) = c'.mapDomain d g := by
    rw [← Finsupp.ext (f := c.mapRange f f.map_zero) k, Finsupp.mapDomain_mapRange _ _ _ _ f.map_add]; rfl
  exact this _ _ (Y.map_c _ G G' π π' φ h e _)

theorem down_cond (le : S ⊆ T) (t i g) : down B le_rfl le (.id _) (Y.cond (toCl _ T) t i g) = Y.cond (toCl _ S) t i g :=
  Y.map_cond _ (fun _ => by simp) t i g

theorem indep {κ : Type} [CommRing κ] [Nontrivial κ] [Algebra (Iwasawa 𝒞.WW G) κ] (f : (B.edge π).𝔸 𝒞.WW →+* κ)
    (hf : ∀ a : Iwasawa 𝒞.WW G, f (algebraMap _ _ a) = algebraMap _ _ a) (ρ : MatRep K.toSubgroup Unit κ)
    (hρ : ∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, g.1 ∈ w.D → ρ g () () = algebraMap _ _ (Iwasawa.of 𝒞.WW (π g))) (t) :
    Gal.Indep (Iwasawa 𝒞.WW G) ρ (pPlaces p) fun i => (Y.cond π t i).mapRange f f.map_zero := by
  have : CA.IsCNL 𝒞.WW := {}
  have eq {v w : B.PrimesAboveP K} (h : B.place w.emb ∈ (B.place v.emb).prime K) : v = w := by simpa using B.pr_eq_iff_place_mem_prime.2 h
  refine ⟨fun i => B.place (Y.e (!t) i).1.emb, fun _ => B.place_mem _, fun i j m => congrArg (B.place ·.emb) (eq m).symm, fun i => HalfMap.isCycle .., fun i => ?_⟩
  suffices ∀ x : Σ v : B.PrimesAboveP K, cmType v.K !t, ∃ h ∈ ρ.localOneCocycles (Iwasawa 𝒞.WW G) (B.place x.1.emb), ∀ y : Σ v : B.PrimesAboveP K, cmType v.K !t, B.place y.1.emb = B.place x.1.emb →
      (Gal.evalChainOnCocycle ((((Y.H y.1 G π).c y.2.1).mapDomain fun s => B.dec y.1.emb s.1).mapRange f f.map_zero) h = 0 ↔ y ≠ x) from
    (this (Y.e (!t) i)).imp fun h k => ⟨k.1, fun j e => (k.2 (Y.e (!t) j) e).trans (Y.e !t).injective.ne_iff⟩
  rintro ⟨v, τ⟩
  obtain ⟨h, m, k⟩ := HalfMap.exists_dual (Y.H v G π) f ρ hf (fun s => hρ _ (B.place_mem _) _ (B.mem_D.2 ⟨s, rfl⟩)) τ
  refine ⟨h, m, ?_⟩
  rintro ⟨w, σ⟩ (e : B.place w.emb = B.place v.emb)
  obtain rfl : v = w := eq (e ▸ Place.mem_prime_self _ _)
  exact (k σ).congr_left.trans (by simp)

theorem exists_xi {ν : Ch K} {s : K.toSubgroup →* ℤˣ} (hν : ∀ g, (ν g : ℂ_[p]) = (s g : ℤ)) (fix : ∀ g : K.toSubgroup, toAbsoluteGalois p g = 1 → s g = 1)
    (triv : ∀ w ∈ pPlaces p, TrivOn s w.D) (un : Z.UnrOut S s) {z} (hz : z ∈ S \ pPlaces p) :
    ∃ Δ : _ → Iwasawa 𝒞.WW (Cl K.toSubgroup S), Gal.IsGal (Iwasawa 𝒞.WW (Cl K.toSubgroup S))
        (.ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp s * universalChar 𝒞.WW K.toSubgroup S)) S (S \ pPlaces p) z Δ ∧
      ∃ X : Xi₁ B K S 𝒞 ν, X.val = fun t => Gal.app (algebraMap _ _ ∘ Δ) (Y.cond (toCl _ S) t) := by
  have : CA.IsCNL 𝒞.WW := {}
  have : CA.IsCNL (Iwasawa 𝒞.WW (Cl K.toSubgroup S)) := {}
  have i : Function.Injective fun u : ℤˣ => ((u : ℤ) : ℂ_[p]) := Int.cast_injective.comp Units.val_injective
  have c : Continuous s := (continuous_of_discreteTopology.isClosedEmbedding i).continuous_iff.2 ((Units.continuous_val.comp ν.continuous).congr hν)
  obtain ⟨Δ, h⟩ := Gal.exists_isGal (ι := Fin (K.toSubgroup.index / 2)) (by rw [Fintype.card_fin]; exact defect B hz) (isRep 𝒞.WW c un)
  obtain ⟨ω, e⟩ : ∃ ω : K.toSubgroup →ₜ* ℤ_[p]ˣ, ∀ g, ω g = Units.map (Int.castRingHom _).toMonoidHom (s g) :=
    ⟨⟨.comp (Units.map (Int.castRingHom ℤ_[p]).toMonoidHom) s, (continuous_of_discreteTopology (f := Units.map (Int.castRingHom ℤ_[p]).toMonoidHom)).comp c⟩, fun _ => rfl⟩
  have one {g} (h : s g = 1) : ω g = 1 := by rw [e, h, map_one]
  exact ⟨Δ, h, ⟨Y.Fr, Y.D, Y.j, Y.coe_j, fun v => Y.H v _ _, ω, ⟨fun g => by rw [e, ← map_pow, Int.units_sq, map_one], fun g h => one (fix g h),
    fun w m g h => one (triv w m g h)⟩, fun w m g h => one (un w m g h), s, fun g => by rw [e]; rfl, hν, _, Y.e, Δ, z, hz, h⟩, rfl⟩

end RankOneConditions
end ArtinSoluble.L.Fam
