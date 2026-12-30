import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.UnramifiedTwists
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.AuxiliaryCharacterSequence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.TrivialInduction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.FieldTowers
open DworkFamily.St (Fld)

theorem res_res {k K M : Fld} [NumberField k] [NumberField K] [NumberField M] (h : k ≤ K) (hKM : K ≤ M)
    (a : Dat k) :
    (letI := ArtinGalois.alg hKM; res M (letI := ArtinGalois.alg h; res K a)) = (letI := ArtinGalois.alg (h.trans hKM); res M a) := by
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg hKM
  let _ := ArtinGalois.alg (h.trans hKM)
  have hT : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 M) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext w m
  show a ((w.under (𝓞 K)).under (𝓞 k)) ((w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 k) * (w.asIdeal.inertiaDeg (𝓞 K) * m)) =
    a (w.under (𝓞 k)) (w.asIdeal.inertiaDeg (𝓞 k) * m)
  have hu : (w.under (𝓞 K)).under (𝓞 k) = w.under (𝓞 k) := by
    ext x; rfl
  have hL : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hf := Ideal.inertiaDeg_tower (R := 𝓞 k) (S := 𝓞 K) (T := 𝓞 M) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [hu, hf, mul_assoc]

theorem map_mem_of_galois {k L : Fld} (hkL : k ≤ L) [NumberField k] [NumberField L]
    (hg : letI := ArtinGalois.alg hkL; IsGalois k L) (σ : CharactersWithLocalConditions.G) (hσ : ∀ x ∈ k, σ x = x) (x : CharactersWithLocalConditions.Qb) (hx : x ∈ L) :
    σ x ∈ L := by
  let _ := ArtinGalois.alg hkL
  have hN : Normal k L := hg.to_normal
  let xL : L := ⟨x, hx⟩
  have hint : IsIntegral k xL := Algebra.IsIntegral.isIntegral xL
  set p := minpoly k xL
  have hp0 : p ≠ 0 := minpoly.ne_zero hint
  have hspl := hN.splits xL
  let ιL : L →+* CharactersWithLocalConditions.Qb := L.val.toRingHom
  have hcomp : ιL.comp (algebraMap k L) = k.val.toRingHom := by ext y; rfl
  have hroot : ((p.map (algebraMap k L)).map ιL).IsRoot (σ x) := by
    rw [Polynomial.map_map, hcomp, Polynomial.IsRoot, Polynomial.eval_map]
    have h0 : Polynomial.eval₂ k.val.toRingHom x p = 0 := by
      have := minpoly.aeval k xL
      have h2 := congrArg ιL this
      rw [map_zero] at h2
      rw [← h2, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]
      rfl
    have hc : (σ : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb).comp k.val.toRingHom = k.val.toRingHom := by
      ext y; exact hσ y y.2
    have h3 : Polynomial.eval₂ k.val.toRingHom (σ x) p = σ (Polynomial.eval₂ k.val.toRingHom x p) := by
      rw [show σ (Polynomial.eval₂ k.val.toRingHom x p) =
        (σ : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb) (Polynomial.eval₂ k.val.toRingHom x p) from rfl, Polynomial.hom_eval₂, hc]
      rfl
    rw [h3, h0, map_zero]
  obtain ⟨y, hy⟩ := hspl.mem_range_of_isRoot (Polynomial.map_ne_zero hp0) hroot
  rw [← hy]; exact y.2

theorem galOver_of {k K L : Fld} [NumberField k] [NumberField L] (hkK : k ≤ K) (hKL : K ≤ L)
    (hg : letI := ArtinGalois.alg (hkK.trans hKL); IsGalois k L) : CharactersWithLocalConditions.GalOver K L := by
  refine ⟨hKL, fun g hgK h hhL => ?_⟩
  rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff] at hgK hhL ⊢
  intro x hx
  have hgi : ∀ y ∈ k, g⁻¹ y = y := by
    intro y hy
    have := hgK y (hkK hy)
    calc g⁻¹ y = g⁻¹ (g y) := by rw [this]
      _ = y := by simp
  have hm := map_mem_of_galois (hkK.trans hKL) hg g⁻¹ hgi x hx
  show g (h (g⁻¹ x)) = x
  rw [hhL _ hm]; simp

section Lemmas₂
variable {F : Type} [Field F] [NumberField F]

theorem ae_sum {ι : Type} (s : Finset ι) (a b : ι → Dat F) (h : ∀ i ∈ s, EqAtAlmostAllPlaces (a i) (b i)) :
    EqAtAlmostAllPlaces (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => exact ae_refl' _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ae_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bd_sum_ex {ι : Type} (s : Finset ι) (a : ι → Dat F) (h : ∀ i ∈ s, ∃ ϑ, 0 < ϑ ∧ Bd ϑ (a i)) :
    ∃ ϑ, 0 < ϑ ∧ Bd ϑ (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simpa using bd_zero 1⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨ϑ1, h1, b1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨ϑ2, h2, b2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨min ϑ1 ϑ2, lt_min h1 h2, bd_add (bd_mono b1 (min_le_left _ _)) (bd_mono b2 (min_le_right _ _))⟩

end Lemmas₂

theorem ind_sum {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {ι : Type}
    (s : Finset ι) (b : ι → Dat K) : ind F (∑ i ∈ s, b i) = ∑ i ∈ s, ind F (b i) := by
  induction s using Finset.induction_on with
  | empty =>
    funext v m
    simp [ind]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ind_add, ih]

theorem layer_full {k' L M : Fld} [NumberField L] [NumberField M] (hlay : ALayer k' L M) : Full k' L M := by
  intro l hl hs B hB hBl ε hε
  refine ⟨1, fun _ => 1, fun _ => cuspFormDatum B, fun _ => ⟨M, inferInstance, le_refl M, B, hlay, hB, hBl,
    (induction_refl M (cuspFormDatum B)).symm⟩, ?_⟩
  have : cuspFormDatum B - ∑ i : Fin 1, (fun _ => (1 : ℂ)) i • (fun _ => cuspFormDatum B) i = 0 := by simp
  rw [this, scalar_product_zero_left, norm_zero]; exact hε

section fam
variable {F : Type} [Field F] [NumberField F]

theorem isobaric_data_of_unitary (S : RamanujanSelberg.RealIsobaricSum F) (hS : S.Unitary) : isobaricSumDatum S = fun v m => ∑ i, cuspFormDatum (S.f i) v m := by
  funext v m
  simp [isobaricSumDatum, hS _]

theorem strong_multiplicity_one_near_constituent (hsmo : VirtualStrongMultiplicityOne) (S T : RamanujanSelberg.RealIsobaricSum F) (hS : IsSum S) (hT : IsSum T) (hae : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum T))
    (j : Fin S.r) : ∃ j', Near (S.f j) (T.f j') := by
  let f : Fin (S.r + T.r) → RamanujanSelberg.Form F := Fin.append S.f T.f
  let c : Fin (S.r + T.r) → ℂ := Fin.append (fun _ => 1) (fun _ => -1)
  have hsph : ∀ i, Sph (f i).φ := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · show Sph (Fin.append S.f T.f (Fin.castAdd T.r a)).φ
      rw [Fin.append_left]; exact hS.2 a
    · show Sph (Fin.append S.f T.f (Fin.natAdd S.r b)).φ
      rw [Fin.append_right]; exact hT.2 b
  have hae' : EqAtAlmostAllPlaces (fun v m => ∑ i, c i * cuspFormDatum (f i) v m) 0 := by
    filter_upwards [hae] with v hv m hm
    have := hv m hm
    rw [isobaric_data_of_unitary S hS.1, isobaric_data_of_unitary T hT.1] at this
    simp only at this
    simp only [Fin.sum_univ_add, f, c, Fin.append_left, Fin.append_right, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, Pi.zero_apply]
    rw [this]; ring
  have key := hsmo F (S.r + T.r) f c hsph hae' (Fin.castAdd T.r j)
  rw [Finset.sum_filter, Fin.sum_univ_add] at key
  simp only [f, c, Fin.append_left, Fin.append_right] at key
  by_contra hno
  push Not at hno
  have h2 : ∑ i : Fin T.r, (if Near (S.f j) (T.f i) then (-1 : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg (hno i)
  rw [h2, add_zero, Finset.sum_boole] at key
  have hmem : j ∈ Finset.univ.filter (fun i => Near (S.f j) (S.f i)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Eventually.of_forall fun _ _ _ => rfl⟩
  have : (Finset.univ.filter (fun i => Near (S.f j) (S.f i))).card = 0 := by exact_mod_cast key
  rw [Finset.card_eq_zero] at this
  rw [this] at hmem; simp at hmem

theorem fam_of_form (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∃ φ : ArtinGalois.Par.Fam F, ArtinGalois.Par.OfForm r f φ := by
  obtain ⟨φ, θ, hθ, -⟩ := (hM.comp a ε r hL F (ArtinGalois.Par.single f) (fun _ => hf)).1
  exact ⟨θ ⟨0, Nat.one_pos⟩, hθ ⟨0, Nat.one_pos⟩⟩

theorem unr_near (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hBa : Base) (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ)
    (hn : Near f g) (v : RamanujanSelberg.Pl F) (hv : Unr v f.φ) : Unr v g.φ := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φ, hφ⟩ := fam_of_form hM hL f hf
  have h1 := hBa.nearPar a ε r hL F f φ hφ
  have hgφ := h1.1 g hg hn
  have h2 := hBa.nearPar a ε r hL F g φ hgφ
  exact (h2.2.2.1 v).1 ((h1.2.2.1 v).2 hv)

theorem sat_near (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hBa : Base) (f : RamanujanSelberg.Form F) (hf : Sph f.φ) :
    ∃ g : RamanujanSelberg.Form F, Sph g.φ ∧ Near f g ∧ ∀ v, Unr v f.φ → ∃ a, RamanujanSelberg.Sat v g.φ a := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  obtain ⟨φ, hφ⟩ := fam_of_form hM hL f hf
  have h1 := hBa.nearPar a ε r hL F f φ hφ
  obtain ⟨g, hg, hn, hs⟩ := h1.2.2.2
  exact ⟨g, hg, hn, fun v hv => hs v ((h1.2.2.1 v).2 hv)⟩

end fam

end ArtinGaloisProofs.e_s3
