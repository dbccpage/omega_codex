import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearedSystems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Primitivity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
noncomputable section
namespace ArtinSoluble.L.Rep.Whole
open Polynomial
open Fix (Lev 𝔸)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

theorem shear_sys [Algebra ℤ_[p] Λ] (θ : Whole D Λ) (S : Lev D.K) :
    shear Λ S (θ.sys.Θ S) = Iwasawa.push _ (Torus.ofCl _ S.S) (θ.sheared.meas S.S) := by
  rw [sheared_meas, shear, RingHom.comp_apply, sys_Θ, Shear.centre_ofCl]
  exact Shear.hom_push (Shear.isHom_cl S) _ _ ((toCl_surjective _ _).forall.2 fun _ => rfl) _

theorem flip_sys [Algebra ℤ_[p] Λ] (θ : Whole D Λ) {S : Lev D.K} (hc : D.CStable S.S)
    (h : Associated (Edge.map (Fam.isHom_conj_inv D.B (L := D.K) (L₁ := D.K) D.c (fun _ => D.conj_mem_K D.c_mem_F) (Shear.mem_of_c S hc)) (.id Λ)
      (Fam.CentralTwist.centre D Λ le_rfl S.S (θ.Θ S))) (Fam.CentralTwist.centre D Λ le_rfl S.S (θ.Θ S))) :
    Associated (flip Λ S hc (θ.sys.Θ S)) (θ.sys.Θ S) := by
  have k := (Shear.isHom_inv S hc).comp (Fix.isHom_ofCl D.B S)
  have := (h.map (Edge.map (Fix.isHom_ofCl D.B S) (.id Λ))).map ((S.edge D.B).twist _ (Shear.inv_root_mem Λ S))
  rw [Lead.map_map _ _ k, ← Shear.centre_ofCl, Shear.twist_cancel _ _ (by simp)] at this
  · rwa [flip_apply, sys_Θ, Shear.centre_ofCl, Lead.map_map (Fix.isHom_ofCl D.B S) (Shear.isHom_inv S hc) k fun _ => rfl]
  · exact fun _ => rfl

theorem through (θ : Whole D Λ) {Z} (h : ∀ 𝓛, IsPrimeSet D.K.toSubgroup 𝓛 → Disjoint D.pR 𝓛 →
    Fam.AtLarge D D.pR 𝓛 fun T hT => Fam.Through D Z 𝓛 (θ.Θ ⟨T, hT.1⟩)) : Fix.Through D.toR θ.sys.Θ := fun 𝓛 h𝓛 dis => by
  have g : D.IsGoodModulus D.pR := D.isGoodModulus_basePlaces
  obtain ⟨T, hT, sub, dis, good, 𝔫, _, le, nm, mem⟩ := h 𝓛 h𝓛 dis
  obtain ⟨y, ker, hy⟩ := Fix.exists_residual ⟨T, hT.1⟩ (Ideal.Quotient.mk 𝔫) (le.trans Ideal.mk_ker.ge)
  have e (a) : a ∈ 𝔫 ↔ y (Edge.map (Fix.isHom_ofCl D.B ⟨T, hT.1⟩) (.id Λ) a) = 0 := by rw [← Ideal.Quotient.eq_zero_iff_mem, hy]; rfl
  refine ⟨⟨T, hT.1⟩, ⟨⟨hT.1, g.R_subset.trans sub⟩, fun w hw n => (em _).elim (g.good w · n) fun k => (good w ⟨hw, k⟩).1,
    fun w hw n => (em _).elim (g.deep w · n) fun k => (good w ⟨hw, k⟩).2⟩, dis, _, RingHom.ker_isPrime y, ker, fun w hw g hg => ?_, mt (e _).2 nm⟩
  have := (e _).1 (mem w g (.inl ⟨hw, hg⟩))
  rw [map_sub, map_one, Shear.map_univ] at this
  exact this

theorem map_span {G H Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
    [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] {E : Edge p G} {E' : Edge p H} {π} (k : E.IsHom E' π) (f : Λ →+* Λ') [IsLocalHom f]
    {δ : Λ} {P : Λ[X]} {x τ φ} (h : x ∈ Ideal.span {algebraMap Λ _ δ * (E.univ Λ τ).1 - 1, P.aeval (E.univ Λ φ).1}) :
    Edge.map k f x ∈ Ideal.span {algebraMap Λ' _ (f δ) * (E'.univ Λ' (π τ)).1 - 1, (P.map f).aeval (E'.univ Λ' (π φ)).1} := by
  have := Ideal.mem_map_of_mem (Edge.map k f) h
  rwa [Ideal.map_span, Set.image_pair, map_sub, map_one, map_mul, Shear.map_const, Shear.map_univ, Shear.map_aeval] at this

section Tower
variable {Λ₀ : Type} [CommRing Λ₀] [CA.IsCNL Λ₀] [PComplete p Λ₀] [Fam.IsIso D.B] {V : Fam.Values D.B D.basic} (hV : V.Laws)
  (θ : Whole D Λ) (𝒯 : Fam.Tower D Λ₀) (f : Λ₀ →+* Λ) [IsLocalHom f] {t : Bool}
  (e : ∀ S : Lev D.K, D.pR ⊆ S.S → θ.Θ S = Edge.spec _ f (𝒯.Θ (Z.reached_K _) V θ.b S.S t))
include hV e

end Tower

theorem edgeRep_map (V : MatRep D.GK (ZMod p) Λ) (b) (S : Lev D.K) :
    (Fam.edgeRep D V b S.S).map (Fix.ofCl D.B Λ S) = tw (.id (𝔸 D.B Λ S)) b (V.base _) := by
  ext g i j
  simp [tw, MatRep.twistBy, Fix.chi, Fix.univ, ← IsScalarTower.algebraMap_apply, Shear.map_const]
  ring

theorem of_galois {V : MatRep D.GK (ZMod p) Λ} {b Θ} (h : Fam.IsGalois D V b Θ) (hV : V.IsRep Λ (pPlaces p)) (S : Lev D.K) (hS : D.R ⊆ S.S)
    (ne : (S.S \ pPlaces p).Nonempty) (t : Bool) :
    ∃ c : Fin (half D.K (ZMod p)) → _, Indep (K := D.K) (Iwasawa Λ (Torus D.K.toSubgroup S.S)) (tw (.id (𝔸 D.B Λ S)) b (V.base _)) c ∧
    ∀ (T : Lev D.K) (h : S.S ⊆ T.S),
    ∃ (M : GModel (K := D.K) (Iwasawa Λ (Torus D.K.toSubgroup T.S)) (tw (.id (𝔸 D.B Λ T)) b (V.base _)) T.S (T.S \ pPlaces p) _) (c' : _),
      (∀ k, c' k ∈ cycles (K := D.K) (tw (.id (𝔸 D.B Λ T)) b (V.base _)) ∧ Chain.map (Fix.lower D.B h) (c' k) = c k) ∧
      Associated (Fix.ofCl D.B Λ T (Θ T.S t)) (M.det c') := by
  have (S : Lev D.K) : CA.IsCNL (Iwasawa Λ (Torus D.K.toSubgroup S.S)) := {}
  have (S : Lev D.K) : CA.IsCNL (Iwasawa Λ (Cl D.K.toSubgroup S.S)) := {}
  let j (S : Lev D.K) := (Iwasawa.push Λ (Torus.ofCl D.K.toSubgroup S.S)).toRingHom
  have (S : Lev D.K) : IsLocalHom (j S) := ⟨(Iwasawa.isLocalHom_push (p := p) _).1⟩
  have hj (S a) : Fix.ofCl D.B Λ S (algebraMap _ _ a) = algebraMap _ _ (j S a) := by simp [j]
  obtain ⟨c, ind, h⟩ := h S.S hS
  refine ⟨fun k => Chain.map (Fix.ofCl D.B Λ S) (c (t, k)), ?_, fun T le => ?_⟩
  · obtain ⟨v, a, b, d⟩ := ind.map (j S) _ (hj S)
    rw [← edgeRep_map]
    exact ⟨fun k => v (t, k), fun _ => a _, fun _ _ => b _ _, fun i => (d (t, i)).imp fun _ h => ⟨h.1, fun k e => (h.2 _ e).trans (by simp)⟩⟩
  obtain ⟨M, c', hc, as⟩ := h T.S le (ne.mono (Set.diff_subset_diff_left le))
  obtain ⟨M', e⟩ := M.exists_map T.level (T.level.toIsPrimeSet.diff (isLevel_pPlaces _).stable).stable Set.diff_subset
    ((R.Main.isRep_univ D.toR (hV.mono T.level.pPlaces_subset) T.level.1 b).base _) (j T) _ (hj T)
  rw [← edgeRep_map]
  refine ⟨M', Chain.map (Fix.ofCl D.B Λ T) ∘ fun k => c' (t, k), fun k => ⟨map_mem_cycles (hc _).1 _, ?_⟩, e _ ▸ (as t).map _⟩
  ext g i
  simp only [← (hc _).2, Chain.map, Function.comp_apply, Finsupp.mapRange_apply]
  exact Fix.push_ofCl ..

variable {X : ArtinSoluble.R.Slice D.toR} (θ : Whole D X.Λ)

theorem isTrue {Θ} (h : Fam.IsGalois D X.V θ.b Θ) (t : Bool) (e : ∀ S : Lev D.K, Θ S.S t = Edge.spec _ (Ideal.Quotient.mk X.𝔓) (θ.Θ S)) :
    θ.sys.IsTrue := fun S hS ne => by
  have hV : X.V.IsRep X.Λbar (pPlaces p) := by
    convert R.Slice.KuriharaSlice.isRep_branch (X := X) (b := false) subset_rfl
    ext; simp
  refine (of_galois h hV S hS.R_subset ne t).imp fun c h => ⟨h.1, fun T le _ => ?_⟩
  rw [← map_sys, sys_Θ, map_Θ, ← e]
  exact h.2 T le

theorem shears : θ.sys.Shears θ.sheared :=
  ⟨shear X.Λ, fun _ _ => shear_lower, fun S => ⟨(R.Divides.shear X.Λ (Shear.toΓ S)).toRingHom.comp (Edge.twist₀ _ (Shear.root_mem X.Λ S)),
    fun a => by rw [shear_meas, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]⟩,
    fun S _ _ => ⟨.of_eq (θ.shear_sys S), shear_algebraMap, shear_univ⟩⟩

theorem flips (h : ∀ S : Lev D.K, D.IsGoodModulus S.S → ∀ hc, Associated (flip X.Λ S hc (θ.sys.Θ S)) (θ.sys.Θ S)) : θ.sys.Flips :=
  ⟨_, D.isGoodModulus_basePlaces, fun S _ hS hc => ⟨_, h S hS hc, fun a => (exists_flip_meas (Λ := X.Λ) hc).elim fun _ k => ⟨_, k.2 a⟩, flip_univ hc⟩⟩

end ArtinSoluble.L.Rep.Whole
