import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.BlockData
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingIntegrality
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.FiniteLocalHeckeRing
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
import Gln.Functoriality.SmallRank.Adeles.UnitaryU22.SkewLatticeBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open BlockSegmentData in
theorem blocksU : BlocksU := by
  intro Λ R _ _ k b c A D Js h6 hb h0 hAD hc
  subst hc
  obtain ⟨P₀, hbl, hξ⟩ := exists_preBlocks A D Js h0 _ rfl
  have hP₀ : ∀ j, 4 ≤ (P₀.bl j).val := fun j => by
    obtain ⟨i, hi, e⟩ := hbl j
    have : i.val ≠ 0 := fun q => h0 (by
      have : i = 0 := Fin.ext q
      rwa [← this])
    rw [e]
    simp only [componentBlock]
    omega
  obtain ⟨P', hlo, hξ'⟩ := exC A D hAD P₀ hP₀ b 1 (by omega)
  have hc1 : (-1 : Λ) * -1 = 1 := by simp
  have hx : ∀ j, blkOf (0 : Fin (k + 1)) 0 0 < P'.bl j := fun j => by
    have := hlo j
    rw [Fin.lt_def]
    simp only [blkOf, Fin.val_zero, if_true]
    omega
  have hn : 4 * Js.card + b + 1 = 1 + (4 * Js.card + b) := by omega
  let G := coordinateSegment A D hAD 0 0 (-1) hc1
  have hG : G.χ = 1 := rfl
  have hPξ : (PartialBlockData.cons G P' hx hn).ξ = P'.ξ := by
    rw [PartialBlockData.cons_ξ, hG]
    exact one_mul P'.ξ
  refine ⟨(PartialBlockData.cons G P' hx hn).toBlocks sProj_orth (fun i r => sProj_comm A D hAD i r) sProj_four h6,
    P'.toBlocks sProj_orth (fun i r => sProj_comm A D hAD i r) sProj_four h6, fun r v i => rfl, rfl, hPξ.symm, ?_, ?_⟩
  · intro r
    show ((PartialBlockData.cons G P' hx hn).ξ r : Λ) = _
    rw [hPξ, hξ', hξ]
  · intro v
    show (PartialBlockData.cons G P' hx hn).φ v = _ * P'.φ (Fin.tail v)
    rw [PartialBlockData.cons_φ]
    have e1 : embSl hn (Sum.inl 0) = 0 := Fin.ext (embSl_inl hn 0)
    have e2 : (fun i => v (embSl hn (Sum.inr i))) = Fin.tail v := by
      funext i
      have : embSl hn (Sum.inr i) = i.succ := Fin.ext (by rw [embSl_inr]; simp; omega)
      rw [this]
      rfl
    rw [e2]
    congr 1
    show (-1 : Λ) * v (embSl hn (Sum.inl 0)) 0 0 0 = _
    rw [e1]
    ring
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedVariables false
namespace ArithmeticGroupCohomology
theorem siegelStratumEmbedding_of_embedding (h1 : Emb) (h2 : LocStr) (h3 : SiegEx) : SiegelStratumEmbedding₂ :=
  SiegelIntegralityBlocks.siegelStratumEmbedding_of_components h1 h3 residueMap_holds bocksteinDataExists_holds latticeBasisLift_holds (parabolicLocalCoordinates_of_residueMap residueMap_holds) blocksU UniformisedCompactification.AdelicMatrixBounds.lattSkew
end ArithmeticGroupCohomology
end
section
open Matrix NumberField CategoryTheory groupCohomology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.SiegelCocycleIndex

theorem cob_transfer {R R' G : Type} [CommRing R] [CommRing R'] [Group G] (A : Rep.{0} R G) (B : Rep.{0} R' G)
    (e : A.V →+ B.V) (he : ∀ g x, e (A.ρ g x) = B.ρ g (e x)) (n : ℕ) {f : (Fin n → G) → A.V} (h : IsCob A n f) :
    IsCob B n (fun γ => e (f γ)) := by
  cases n with
  | zero =>
    have h0 : f = 0 := h
    subst h0
    funext γ
    exact map_zero e
  | succ m =>
    obtain ⟨φ, rfl⟩ := h
    refine ⟨fun γ => e (φ γ), funext fun γ => ?_⟩
    rw [CocyclesAsFunctions.d_int, CocyclesAsFunctions.d_int, map_add, map_sum, he]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (map_zsmul e _ _).symm

theorem cob_pull {R G H : Type} [CommRing R] [Group G] [Group H] (f : G →* H) (A : Rep.{0} R H) {n : ℕ}
    {c : (Fin n → H) → A.V} (h : IsCob A n c) : IsCob (Rep.res f A) n (fun γ => c (f ∘ γ)) :=
  CocyclesAsFunctions.cob_cm f (𝟙 _) n h

variable {F : Type} [Field F] [NumberField F]

theorem two_pts {x y : GLq F 2} (hx : x ∈ Subgroup.center (GLq F 2)) (hy : y ∈ Subgroup.center (GLq F 2))
    (dx : GeneralLinearGroup.det x = 1) (dy : GeneralLinearGroup.det y = 1) (nx : x ≠ 1) (ny : y ≠ 1) : x = y := by
  have key : ∀ z : GLq F 2, z ∈ Subgroup.center (GLq F 2) → GeneralLinearGroup.det z = 1 → z ≠ 1 →
      z = GeneralLinearGroup.scalar (Fin 2) (-1 : Fˣ) := fun z hz dz nz => by
    rw [GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨s, rfl⟩ := hz
    have h2 : s = 1 ∨ s = -1 := by
      have := congrArg Units.val dz
      simpa [GeneralLinearGroup.scalar, Matrix.det_fin_two] using this
    rcases h2 with rfl | rfl
    · exact absurd (map_one _) nz
    · rfl
  rw [key x hx dx nx, key y hy dy ny]

theorem mk_conj (g x : GLa F 2) : ProjGenLinGroup.mk ((MulAut.conj g⁻¹).toMonoidHom x) =
    (MulAut.conj (ProjGenLinGroup.mk g)⁻¹).toMonoidHom (ProjGenLinGroup.mk x) := by
  show ProjGenLinGroup.mk (g⁻¹ * x * g⁻¹⁻¹) = (ProjGenLinGroup.mk g)⁻¹ * ProjGenLinGroup.mk x * (ProjGenLinGroup.mk g)⁻¹⁻¹
  simp only [map_mul, map_inv]

section tw
variable {S Λ : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] {L' : Level Λ (PGa F)} {L : Level S (GLa F 2)}
  {η : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ}

def toBar (hK : L'.K = L.K.map ProjGenLinGroup.mk) (g : GLa F 2) :
    stabAt (rationalToAdelicGL₅ F 2) L.K g →* stabAt (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g) :=
  (ProjGenLinGroup.mk.comp (stabAt (rationalToAdelicGL₅ F 2) L.K g).subtype).codRestrict _ fun γ => by
    show (MulAut.conj (ProjGenLinGroup.mk g)⁻¹).toMonoidHom (ProjGenLinGroup.mk (rationalToAdelicGL₅ F 2 γ.1)) ∈ L'.K
    rw [← mk_conj, hK]
    exact ⟨_, γ.2, rfl⟩

theorem lev_eq (hK : L'.K = L.K.map ProjGenLinGroup.mk) (g : GLa F 2) (γ : stabAt (rationalToAdelicGL₅ F 2) L.K g) :
    (toLev (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g) (toBar hK g γ)).1 =
      ProjGenLinGroup.mk (toLev (rationalToAdelicGL₅ F 2) L.K g γ).1 :=
  (mk_conj g (rationalToAdelicGL₅ F 2 γ.1)).symm

theorem char_eq (hK : L'.K = L.K.map ProjGenLinGroup.mk) (hη : ∀ x : Fˣ, η (AutomorphicRepresentationsGL.principalIdele₂ F x).2 = 1)
    (hc : ∀ g ∈ L.K, algebraMap S Λ (L.chi g) = L'.chi (ProjGenLinGroup.mk g) * η (GeneralLinearGroup.det g))
    (g : GLa F 2) (γ : stabAt (rationalToAdelicGL₅ F 2) L.K g) :
    algebraMap S Λ (((L.χ (toLev (rationalToAdelicGL₅ F 2) L.K g γ))⁻¹ : Sˣ) : S) =
      (((L'.χ (toLev (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g) (toBar hK g γ)))⁻¹ : Λˣ) : Λ) := by
  set k := toLev (rationalToAdelicGL₅ F 2) L.K g γ with hk
  set k' := toLev (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g) (toBar hK g γ) with hk'
  have e := hc k.1 k.2
  have dk : GeneralLinearGroup.det k.1 = GeneralLinearGroup.det (rationalToAdelicGL₅ F 2 γ.1) := by
    show GeneralLinearGroup.det (g⁻¹ * rationalToAdelicGL₅ F 2 γ.1 * g⁻¹⁻¹) = _
    simp only [map_mul, map_inv, inv_inv]
    rw [mul_comm (GeneralLinearGroup.det g)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [dk, det_one_rat η hη, Units.val_one, mul_one, ← lev_eq hK g γ, chi_mem L k, chi_mem L' k'] at e
  have eu : Units.map (algebraMap S Λ).toMonoidHom (L.χ k) = L'.χ k' := Units.ext e
  rw [← eu]
  exact congrArg Units.val (map_inv (Units.map (algebraMap S Λ).toMonoidHom) (L.χ k))

abbrev dOne (L : Level S (GLa F 2)) (g : GLa F 2) : Subgroup (stabAt (rationalToAdelicGL₅ F 2) L.K g) :=
  ((GeneralLinearGroup.det : GLq F 2 →* Fˣ).comp (stabAt (rationalToAdelicGL₅ F 2) L.K g).subtype).ker

abbrev toBar1 (hK : L'.K = L.K.map ProjGenLinGroup.mk) (g : GLa F 2) :
    dOne L g →* stabAt (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g) := (toBar hK g).comp (dOne L g).subtype

theorem ker_facts (hK : L'.K = L.K.map ProjGenLinGroup.mk) (g : GLa F 2) :
    let p := (toBar1 hK g).rangeRestrict
    Finite p.ker ∧ p.ker ≤ Subgroup.center (dOne L g) ∧ ∀ [Finite p.ker], Nat.card p.ker ≤ 2 := by
  intro p
  have hc : ∀ x : p.ker, x.1.1.1 ∈ Subgroup.center (GLq F 2) ∧ GeneralLinearGroup.det x.1.1.1 = 1 := fun x => by
    have h1 : toBar1 hK g x.1 = 1 := by
      have := MonoidHom.mem_ker.1 x.2
      exact congrArg Subtype.val this
    have h2 : ProjGenLinGroup.mk x.1.1.1 = 1 := congrArg Subtype.val h1
    exact ⟨ProjGenLinGroup.mk_eq_one.1 h2, MonoidHom.mem_ker.1 x.1.2⟩
  classical
  have hi : Function.Injective fun x : p.ker => decide (x.1.1.1 = 1) := fun x y h => by
    have h' : x.1.1.1 = 1 ↔ y.1.1.1 = 1 := by simpa using h
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    by_cases hx : x.1.1.1 = 1
    · rw [hx, h'.1 hx]
    · exact two_pts (hc x).1 (hc y).1 (hc x).2 (hc y).2 hx fun hy => hx (h'.2 hy)
  refine ⟨Finite.of_injective _ hi, fun x hx => Subgroup.mem_center_iff.2 fun y => ?_, fun {_} => ?_⟩
  · have := (hc ⟨x, hx⟩).1
    exact Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.1 this y.1.1))
  · simpa using Nat.card_le_card_of_injective _ hi

theorem image_eq (hK : L'.K = L.K.map ProjGenLinGroup.mk) (g : GLa F 2) :
    (toBar1 hK g).range = ((stabAt (rationalToAdelicGL₅ F 2) L.K g ⊓ (GeneralLinearGroup.det : GLq F 2 →* Fˣ).ker).map
      ProjGenLinGroup.mk).subgroupOf (stabAt (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g)) := by
  ext x
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.1.1, ⟨d.1.2, d.2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, e⟩
    exact ⟨⟨⟨y, h1⟩, h2⟩, Subtype.ext e⟩

theorem comp_cob (h3 : ResInj) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (hJ : IsLev J) (hL' : L'.K = prodSubgroupPGL J)
    (hL : L.K = prodGL J) (hK : L'.K = L.K.map ProjGenLinGroup.mk) (h2 : IsUnit (2 : Λ))
    (hη : ∀ x : Fˣ, η (AutomorphicRepresentationsGL.principalIdele₂ F x).2 = 1)
    (hd : ∀ g ∈ L.K, GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g) ∈ L.K)
    (hc : ∀ g ∈ L.K, algebraMap S Λ (L.chi g) = L'.chi (ProjGenLinGroup.mk g) * η (GeneralLinearGroup.det g))
    (g : GLa F 2) (n : ℕ) (c : (Fin n → stabAt (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g)) → Λ)
    (hcoc : IsCoc (compRep L' (rationalToAdelicPGL F) (ProjGenLinGroup.mk g) Λ) n c)
    (hcob : IsCob (compRep L (rationalToAdelicGL₅ F 2) g Λ) n
      (fun γ => (η (GeneralLinearGroup.det g) : Λ) * c (fun i => toBar hK g (γ i)))) :
    IsCob (compRep L' (rationalToAdelicPGL F) (ProjGenLinGroup.mk g) Λ) n c := by
  have hidx := ArithmeticGroupCohomology.SiegelCocycleIndex.idxFin F J hJ (by rw [← hL]; exact hd) g
  rw [← hL, ← hL', ← image_eq hK g] at hidx
  obtain ⟨hfi, m, hm⟩ := hidx
  set B := compRep L' (rationalToAdelicPGL F) (ProjGenLinGroup.mk g) Λ with hB
  set H := (toBar1 hK g).range with hH
  let p := (toBar1 hK g).rangeRestrict
  obtain ⟨hf, hz, hle⟩ := ker_facts hK g
  have hcard : IsUnit (Nat.card p.ker : Λ) := by
    have h0 : 0 < Nat.card p.ker := Nat.card_pos
    have h1 : Nat.card p.ker ≤ 2 := hle
    obtain h | h : Nat.card p.ker = 1 ∨ Nat.card p.ker = 2 := by omega
    · rw [h]; simp
    · rw [h]; simpa using h2
  let u : Λˣ := η (GeneralLinearGroup.det g)
  let e : Λ →+ Λ := AddMonoidHom.mulLeft ((u⁻¹ : Λˣ) : Λ)
  have he : ∀ (d : dOne L g) (x : Λ), e ((Rep.res (dOne L g).subtype (compRep L (rationalToAdelicGL₅ F 2) g Λ)).ρ d x) =
      (Rep.res p (Rep.res H.subtype B)).ρ d (e x) := fun d x => by
    show ((u⁻¹ : Λˣ) : Λ) * ((((L.χ (toLev (rationalToAdelicGL₅ F 2) L.K g d.1))⁻¹ : Sˣ) : S) • x) =
      (((L'.χ (toLev (rationalToAdelicPGL F) L'.K (ProjGenLinGroup.mk g) (toBar hK g d.1)))⁻¹ : Λˣ) : Λ) • (((u⁻¹ : Λˣ) : Λ) * x)
    rw [Algebra.smul_def, char_eq hK hη hc g d.1, smul_eq_mul]
    ring
  have s1 := cob_transfer _ (Rep.res p (Rep.res H.subtype B)) e he n (cob_pull (dOne L g).subtype _ hcob)
  have s2 : IsCob (Rep.res p (Rep.res H.subtype B)) n (fun γ => (fun x => c (H.subtype ∘ x)) (p ∘ γ)) := by
    have ef : (fun γ : Fin n → dOne L g => (fun x => c (H.subtype ∘ x)) (p ∘ γ)) = fun γ =>
        e ((u : Λ) * c (fun i => toBar hK g (((dOne L g).subtype ∘ γ) i))) := funext fun γ => by
      show c _ = ((u⁻¹ : Λˣ) : Λ) * ((u : Λ) * c _)
      rw [← mul_assoc, Units.inv_mul, one_mul]
      rfl
    rw [ef]
    exact s1
  have s3 := infl_cob (Rep.res H.subtype B) p (toBar1 hK g).rangeRestrict_surjective hz hcard n
    (fun x => c (H.subtype ∘ x)) s2
  have hi : Function.Injective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype B)) n).hom :=
    h3 Λ _ H B hfi (by rw [hm]; simpa using h2.pow m) n
  exact CocyclesAsFunctions.cob_of_inj H.subtype (𝟙 _) n hi hcoc s3
end tw
end ArithmeticGroupCohomology.SiegelCocycleIndex
end
end
section
open Matrix NumberField CategoryTheory groupCohomology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem SiegelCocycleIndex.isCocycle_of_isCoboundary₂ {R G : Type} [CommRing R] [Group G] (A : Rep.{0} R G) (n : ℕ) {f : (Fin n → G) → A.V}
    (h : IsCob A n f) : IsCoc A n f := by
  cases n with
  | zero =>
    have h0 : f = 0 := h
    subst h0
    exact map_zero _
  | succ m =>
    obtain ⟨φ, rfl⟩ := h
    have := congr($(inhomogeneousCochains.d_comp_d m A).hom φ)
    exact this

theorem beta (h1 : SemiMap) (h2 : CompTest) (h3 : ResInj) : Beta := by
  intro F _ _ S Λ T T' _ _ _ _ _ _ _ J L' a' L a η q hJ hL' hL hu hη hd hc
  have hK : L'.K = L.K.map ProjGenLinGroup.mk := by rw [hL', hL]; rfl
  let b : (coef a' Λ (rationalToAdelicPGL F)).V →+ (coef a Λ (rationalToAdelicGL₅ F 2)).V :=
    { toFun := fun x => (⟨detTwistFunction η (Fn.val (a := a') (N := Λ) x), SiegelCocycleIndex.detTwist_mem_sub hK hc (Subtype.property x)⟩ : Fn a Λ)
      map_zero' := Fn.ext (a := a) (N := Λ) fun g => mul_zero _
      map_add' := fun x y => Fn.ext (a := a) (N := Λ) fun g => mul_add _ _ _ }
  have hb : ∀ (γ : GLq F 2) (x : (coef a' Λ (rationalToAdelicPGL F)).V), b ((coef a' Λ (rationalToAdelicPGL F)).ρ (ProjGenLinGroup.mk γ) x) =
      (coef a Λ (rationalToAdelicGL₅ F 2)).ρ γ (b x) := fun γ x => Fn.ext (a := a) (N := Λ) fun g => by
    show (η (GeneralLinearGroup.det g) : Λ) * Fn.val (a := a') (N := Λ) x
        ((rationalToAdelicPGL F (ProjGenLinGroup.mk γ))⁻¹ * ProjGenLinGroup.mk g) =
      (η (GeneralLinearGroup.det ((rationalToAdelicGL₅ F 2 γ)⁻¹ * g)) : Λ) * Fn.val (a := a') (N := Λ) x
        (ProjGenLinGroup.mk ((rationalToAdelicGL₅ F 2 γ)⁻¹ * g))
    have e : (η (GeneralLinearGroup.det ((rationalToAdelicGL₅ F 2 γ)⁻¹ * g)) : Λ) = η (GeneralLinearGroup.det g) := by
      rw [map_mul, map_mul, map_inv, map_inv, SiegelCocycleIndex.det_one_rat η hη, inv_one, one_mul]
    rw [e, map_mul, map_inv]
    rfl
  obtain ⟨β, -, hT, hI⟩ := h1 T T' (GLq F 2) (PGq F) ProjGenLinGroup.mk (coef a' Λ (rationalToAdelicPGL F)) (coef a Λ (rationalToAdelicGL₅ F 2)) b q hb
  refine ⟨⟨β, hI.1 fun z hz hcob => ?_, fun t t' ht x => hT t t' (fun y => Fn.ext (a := a) (N := Λ) fun g => ?_) x⟩,
    fun f hf => ⟨SiegelCocycleIndex.detTwist_mem_sub hK hc hf, fun w δ hfin => SiegelCocycleIndex.transl_hk_twf_eq_smul_twf J hL hc f w δ hfin⟩⟩
  · have cover : ∀ {𝒢 Γ : Type} [Group 𝒢] [Group Γ] (K : Subgroup 𝒢) (ι : Γ →* 𝒢) (g : 𝒢),
        ∃ γ, ∃ y ∈ (Set.univ : Set 𝒢), y⁻¹ * (ι γ * g) ∈ K := fun K ι g =>
      ⟨1, g, trivial, by simp [one_mem]⟩
    have c' := h2 Λ T' (PGq F) (PGa F) L' a' (rationalToAdelicPGL F) Λ q z Set.univ (cover _ _) hz
    have c0 := h2 S T (GLq F 2) (GLa F 2) L a (rationalToAdelicGL₅ F 2) Λ q (fun γ => b (z fun i => ProjGenLinGroup.mk (γ i)))
      Set.univ (cover _ _) (SiegelCocycleIndex.isCocycle_of_isCoboundary₂ _ q hcob)
    refine c'.1 fun gb _ => ?_
    obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective gb
    exact SiegelCocycleIndex.comp_cob h3 J hJ hL' hL hK hu hη hd hc g q _ (c'.2 _).1 ((c0.2 g).2 hcob)
  · exact (congrFun (ht _ (Subtype.property y)) g).symm
end ArithmeticGroupCohomology
end
end
