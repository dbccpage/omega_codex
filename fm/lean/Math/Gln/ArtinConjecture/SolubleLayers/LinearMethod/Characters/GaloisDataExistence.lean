import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormGerms
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

namespace GaloisDataExistence₂
open Function

section
variable {A R G H : Type} [CommRing A] [CommRing R] [Algebra A R] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem bijOn_comp {ρ : MatRep H Unit R} (e : G ≃ₜ* H) (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] :
    Set.BijOn (· ∘ e) (ρ.cocycleFam A ∅ M : Set (H → Unit → M)) (MatRep.cocycleFam A (ρ.comp e.toMonoidHom) ∅ M) :=
  ⟨fun h k => ⟨fun a b => (congrArg h (map_mul e a b)).trans (k.mul _ _), k.cont.comp e.continuous, by simp⟩, e.surjective.injective_comp_right.injOn,
    fun h k => ⟨h ∘ e.symm, ⟨e.surjective.forall₂.mpr fun a b => by simp only [comp_apply, map_mul, e.symm_apply_apply]; exact k.mul a b,
      k.cont.comp e.symm.continuous, by simp⟩, by ext; simp⟩⟩

theorem presents_comp {ρ : MatRep H Unit R} (e : G ≃ₜ* H) {m n : Type} [Fintype n] {D : Matrix m n R} {u} (h : Presents (ρ.cocycleFam A ∅) D u) :
    Presents (MatRep.cocycleFam A (ρ.comp e.toMonoidHom) ∅) D (u ∘ e) := fun M _ _ _ _ => (bijOn_comp e M).comp (h M)

open Net Model MatRep in
theorem local_extend [CA.IsCNL A] (A' : Type) [CommRing A'] [CA.IsCNL A'] [Algebra A A'] [IsLocalHom (algebraMap A A')] [Algebra A' R] [IsScalarTower A A' R]
    {ρ : MatRep K.toSubgroup Unit R} (hρ : ρ.IsRep A S) (w : Place p) (M : Type) [AddCommGroup M] [Module R M] [Module A M] [Module A' M]
    [IsScalarTower A R M] [IsScalarTower A' R M] : SetLike.coe ((ρ.loc w).cocycleFam A' ∅ M) = (ρ.loc w).cocycleFam A ∅ M := by
  have : CompactSpace ↥(w.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  have r := hρ.res (inf_le_right : w.D ⊓ K.toSubgroup ≤ _)
  obtain ⟨c, D, u, -, k, -⟩ := (counts_local (K := K) (w := w)).exists_model
    (virtProP_inf_eps (r.cont.virtProP r.p_mem) r.cont.isClosed_ker' continuous_epsOn) continuous_epsOn inf_le_right
  have P := k.presents (Eqns.bounded_cocycle _) r.cont r.p_mem inf_le_left (F := (ρ.loc w).cocycleFam A ∅) (fun _ _ _ _ _ _ => Eqns.sol_cocycle) M
  have P' := k.presents (Eqns.bounded_cocycle _) (r.extend A').cont (r.extend A').p_mem inf_le_left
    (F := (ρ.loc w).cocycleFam A' ∅) (fun _ _ _ _ _ _ => Eqns.sol_cocycle) M
  simp only [limMat, limRow, r.cont.lim_extend r.p_mem A'] at P P'
  exact P'.image_eq.symm.trans P.image_eq

theorem multi_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] (M : MultilinearMap R (fun i => G i →₀ R) R) {F : (∀ i, G i) → R}
    (hF : ∀ x, M (fun i => .single (x i) 1) = F x) (χ : ∀ i, G i →* R) (ne : ∀ i, ∃ g, IsUnit (χ i g - 1))
    (coc : ∀ x i a b, F (update x i (a * b)) = F (update x i a) + χ i a * F (update x i b)) (z : ∀ x : ∀ i, G i, (∀ i, x i ∈ commutator _) → F x = 0)
    (c : ∀ i, G i →₀ R) (hc : ∀ i, Gal.val (c i) (χ i · - 1) = 0) : M c = 0 := by
  replace coc (c i a b) : M (update c i (.single (a * b) 1)) = M (update c i (.single a 1)) + χ i a * M (update c i (.single b 1)) := by
    rw [← sub_eq_zero, ← smul_eq_mul (χ i a), ← M.map_update_smul, ← M.map_update_add, ← M.map_update_sub]
    generalize e : Finsupp.single (a * b) (1 : R) - _ = r
    let N := M.compLinearMap (M₁ := fun i => G i →₀ R) (update (fun _ => .id) i (Finsupp.linearCombination R fun _ => r))
    have k (c : ∀ i, G i →₀ R) {g} (h : c i = .single g 1) : N c = M (update c i r) := congrArg M (eq_update_iff.mpr ⟨by simp [h], fun j n => by simp [n]⟩)
    have : N = 0 := Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun x => by
      have := coc x i a b
      simp only [← hF, apply_update fun i (g : G i) => Finsupp.single g (1 : R)] at this
      rw [k _ (g := x i) rfl, ← e, M.map_update_sub, M.map_update_add, M.map_update_smul]
      exact sub_eq_zero.mpr this
    simpa [this] using (k (update c i (.single 1 1)) (update_self ..)).symm
  suffices ∀ (s : Finset ι) (y : ∀ i, G i →₀ R), (∀ i, i ∈ s ∧ y i = c i ∨ ∃ g ∈ commutator _, y i = .single g 1) → M y = 0 from this .univ c (by simp)
  intro s
  induction s using Finset.induction with
  | empty => intro y h; choose x m e using fun i => (h i).resolve_left (by simp); rw [funext e, hF, z x m]
  | insert i s _ ih =>
    intro y h
    have van (g) (m : g ∈ commutator _) : M (update y i (.single g 1)) = 0 := ih _ fun j => by
      obtain rfl | n := eq_or_ne j i
      exacts [.inr ⟨g, m, by simp⟩, by simpa [n] using h j]
    rw [← update_eq_self i y]
    obtain ⟨-, e⟩ | ⟨g, m, e⟩ := h i <;> rw [e]
    swap; exact van g m
    obtain ⟨a, u⟩ := ne i
    have key (x) : (χ i a - 1) * M (update y i x) = M (update y i (.single a 1)) * Gal.val x (χ i · - 1) := by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [M.map_update_add, mul_add, a, b, map_add]
      | single g r =>
        have := coc y i (g * a) (a⁻¹ * g⁻¹ * a⁻¹⁻¹ * g⁻¹⁻¹)
        rw [van (a⁻¹ * g⁻¹ * a⁻¹⁻¹ * g⁻¹⁻¹) (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)),
          show g * a * (a⁻¹ * g⁻¹ * a⁻¹⁻¹ * g⁻¹⁻¹) = a * g by group, coc, coc] at this
        rw [Gal.val, Finsupp.linearCombination_single, ← Finsupp.smul_single_one g r, M.map_update_smul, smul_eq_mul, smul_eq_mul]
        linear_combination r * this
    rw [← u.mul_right_eq_zero, key, hc, mul_zero]

end

theorem cases (hω : IsBranch ω) (g) : ω g = 1 ∨ ω g = -1 := (Units.inv_eq_self_iff _).mp (inv_eq_of_mul_eq_one_left ((sq _).symm.trans (hω.sq g)))

theorem smooth (hω : IsBranch ω) : IsLocallyConstant ω := by
  have := (Set.toFinite ({1, -1} : Set ℤ_[p]ˣ)).to_subtype
  exact (IsLocallyConstant.of_discrete (X := ({1, -1} : Set ℤ_[p]ˣ)) Subtype.val).comp_continuous (ω.continuous.subtype_mk (cases hω))

variable (P W)

def locEquiv (v) : P.G v ≃ₜ* ↥((B.place (P.g v)).D ⊓ K.toSubgroup) :=
  have : CompactSpace (P.G v) := isCompact_iff_compactSpace.mp (P.F v).fixingSubgroup_isClosed.isCompact
  .mk' (Continuous.homeoOfEquivCompactToT2 (f := .ofBijective (fun g => ⟨B.dec (P.g v) g, B.mem_D.mpr ⟨g, rfl⟩, (P.loc v g).2⟩)
    ⟨fun _ _ e => Subtype.ext (B.dec_injective _ (congrArg Subtype.val e)), fun x =>
      let ⟨s, e⟩ := B.mem_D.mp x.2.1; ⟨⟨s, (P.fld v s).mpr (e ▸ x.2.2)⟩, Subtype.ext e⟩⟩)
    (((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _)) fun a b => Subtype.ext (map_mul (B.dec (P.g v)) a.1 b.1)

theorem finrank_eq (v) : Module.finrank ℚ_[p] (P.F v) = 2 * P.a v := by
  simpa using (Fintype.card_of_bijective (P.list v).bij).symm

theorem a_pos (v) : 0 < P.a v := by have := finrank_eq P v ▸ Module.finrank_pos; omega

theorem pDeg_eq (v) : Dual.pDeg K (B.place (P.g v)) = 2 * P.a v := by
  have : B.fld K (P.g v) = P.F v := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (P.F v)]; exact congrArg IntermediateField.fixedField (Subgroup.ext fun s => (P.fld v s).symm)
  rw [Dual.pDeg, if_pos (B.place_mem _), ← B.finrank_fld, this, finrank_eq]

theorem defect (hK : Ground B K) (hT : IsLevel K T) {w} (hw : w ∈ T \ pPlaces p) : Gal.Defect K T (T \ pPlaces p) w (Fintype.card P.EmbeddingIndex) := by
  obtain ⟨fr, e, -⟩ := P.exists_frame true hK
  rw [← etale_eq (B := B) (t := true)] at hw ⊢
  rw [Fintype.card_congr e]; exact fr.defect (good B _) (hK.isOver _) hT hw

theorem isRep_univ [IsFiniteZpModule p (Cl K.toSubgroup T)] (hT : IsLevel K T) (hω : IsBranch ω) (un : Z.UnrOut T ω) : (univ W T ω).IsRep (Iwasawa W (Cl K.toSubgroup T)) T := by
  convert (isRep_universalChar W hT).twist (χ := (Units.map ((algebraMap W _).comp (algebraMap ℤ_[p] W)).toMonoidHom).comp ω.toMonoidHom)
    (.of_isLocallyConstant ((smooth hω).comp fun u => algebraMap W (Iwasawa W (Cl K.toSubgroup T)) (algebraMap ℤ_[p] W u))) fun g ⟨w, a, b⟩ => by simp [un w a g b]
  exact MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [univ]

theorem app_comp {ι σ G R : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [CommRing R] (F : (ι → G) → R) (k : ι ≃ σ) (c) : Gal.app (fun g => F (g ∘ k)) c = Gal.app F (c ∘ k) := by
  obtain ⟨f, h, s⟩ := Gal.exists_multilinear F
  simpa [h, s, Finsupp.linearCombination_apply, comp_def] using Gal.app_multilinear (f.domDomCongr k) (Finsupp.single · 1) c

open Net Model in
theorem presents_local {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] {w : Place p} [CompactSpace ↥(w.D ⊓ K.toSubgroup)]
    {ρ : MatRep ↥(w.D ⊓ K.toSubgroup) Unit R} (r : ρ.IsRep A .univ) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) R) (u : _), Presents (ρ.cocycleFam A ∅) D u ∧ n = m + (1 + Dual.pDeg K w) := by
  obtain ⟨m, n, D, u, _, pr, -, k⟩ := (counts_local (K := K) (w := w)).presents continuous_epsOn (Eqns.bounded_cocycle _)
    bounded_invEqns r.p_mem r.cont (r.tate (Set.subset_univ _)).cont (tate_eq r.p_mem ρ) (ρ.cocycleFam A ∅)
    (fun M _ _ _ _ => (localInv ((ρ.tate A).tensor M) w).comap (LinearMap.proj ())) (fun _ _ _ _ _ _ => Eqns.sol_cocycle)
    fun _ _ _ _ _ _ => sol_invEqns.trans ⟨fun a g _ => a g, fun a g => a g g.2.1⟩
  exact ⟨m, n, D, u, pr, by simpa using k⟩

theorem exists_isLocDet {G 𝒢 ι Λ : Type} [Group G] [TopologicalSpace G] [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] [Fintype ι] [DecidableEq ι]
    [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] {w : Place p} (e : G ≃ₜ* ↥(w.D ⊓ K.toSubgroup)) (π : G →ₜ* 𝒢) (h : Fintype.card ι = Dual.pDeg K w) :
    ∃ d : (Option ι → G) → _, Gal.IsLocDet (Iwasawa Λ 𝒢) (.ofChar ((Iwasawa.univChar Λ 𝒢).comp π.toMonoidHom)) d := by
  have : CompactSpace ↥(w.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  obtain ⟨π, rfl⟩ : ∃ q : ↥(w.D ⊓ K.toSubgroup) →ₜ* 𝒢, q.comp ⟨e.toMonoidHom, e.continuous⟩ = π :=
    ⟨π.comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩, ContinuousMonoidHom.ext fun g => congrArg π (e.symm_apply_apply g)⟩
  let ρ := MatRep.ofChar ((Iwasawa.univChar Λ 𝒢).comp π.toMonoidHom)
  have c : ArtinSoluble.IsCont (Iwasawa Λ 𝒢) fun g => (Iwasawa.univChar Λ 𝒢 g : Iwasawa Λ 𝒢) := open MatRep in isCont_char_iff.2 fun n => by
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒢 _ (PComplete.mem_maximalIdeal p Λ) n
    rw [Iwasawa.maximalIdeal_eq]; exact mem_of_superset U.mem_nhds_one hU
  have r : ρ.IsRep (Iwasawa Λ 𝒢) .univ := by
    unfold ρ; generalize Iwasawa.univChar Λ 𝒢 = χ at c
    rw [show MatRep.ofChar (χ.comp π.toMonoidHom) = MatRep.twist (ι := Unit) 1 (χ.comp π.toMonoidHom) from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp]
    exact (MatRep.IsRep.one (PComplete.mem_maximalIdeal p (Iwasawa Λ 𝒢))).twist (c.comp π.continuous) fun _ ⟨_, n, _⟩ => (n trivial).elim
  obtain ⟨m, n, D, u, pr, k⟩ := presents_local r
  have eq : MatRep.ofChar ((Iwasawa.univChar Λ 𝒢).comp (π.comp ⟨e.toMonoidHom, e.continuous⟩).toMonoidHom) = ρ.comp e.toMonoidHom := by
    unfold ρ; generalize Iwasawa.univChar Λ 𝒢 = χ
    exact MonoidHom.ext fun g => Matrix.ext fun _ _ => by rw [MonoidHom.comp_apply _ e.toMonoidHom, MatRep.ofChar_apply, MatRep.ofChar_apply]; rfl
  rw [eq]
  have := Gal.exists_isDet (ι := Option ι) (e := id) (presents_comp e pr) (by rw [k, Fintype.card_option, h, add_comm 1])
  exact this

end GaloisDataExistence₂

theorem isBranch_one : IsBranch (1 : K.toSubgroup →ₜ* ℤ_[p]ˣ) := ⟨fun _ => one_pow 2, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem wide_mono (h : Wide (halfSystemType B t) K S) (hT : IsLevel K T) (k : S ⊆ T) : Wide (halfSystemType B t) K T := 
  ⟨hT, h.et.mono (by rw [etale_eq, etale_eq]; exact Set.diff_subset_diff_left k), h.onto.imp fun _ h => ⟨h.1.trans k, h.2⟩⟩

theorem exists_isDet₀ {v : P.V} {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
    (A : Rec.Ab (P.F v) 𝒢) {a : ℕ} (h : Module.finrank ℚ_[p] (P.F v) = 2 * a) : ∃ d, IsDet₀ (a := a) A d := by
  have : CA.IsCNL ℤ_[p] := {}
  refine GaloisDataExistence₂.exists_isLocDet (GaloisDataExistence₂.locEquiv P v) A.gal ?_
  rw [GaloisDataExistence₂.pDeg_eq, ← GaloisDataExistence₂.finrank_eq, h]; simp [two_mul]

namespace Places
variable {Δ F : P.Form W T}

variable (P W) in
theorem exists_isDets (hK : Ground B K) (hT : IsLevel K T) : ∃ d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T)), P.IsDets d := by
  have := System.zpFinite hT
  choose m n D u _ pr _ k using fun v => (isRep_universalChar W hT).exists_presents_local (B.place (P.g v))
  choose d h using fun v => Gal.exists_isDet (ι := Option (Fin (P.a v) ⊕ Fin (P.a v))) (e := id) (GaloisDataExistence₂.presents_comp (GaloisDataExistence₂.locEquiv P v) (pr v))
    (by simp [k, GaloisDataExistence₂.pDeg_eq]; omega)
  exact ⟨d, h⟩

theorem IsDets.baseChange (hT : IsLevel K T) (h : P.IsDets d) {R : Type} [CommRing R] [CA.IsCNL R] (f : Iwasawa W (Cl K.toSubgroup T) →+* R) [hf : IsLocalHom f]
    (v) {χ : P.G v →* Rˣ} (e : ∀ g, χ g = f (Iwasawa.of W (toCl _ T (P.loc v g)))) : Gal.IsLocDet R (.ofChar χ) (f ∘ d v) := by
  have := System.zpFinite hT
  let _ := f.toAlgebra
  have : IsLocalHom (algebraMap (Iwasawa W (Cl K.toSubgroup T)) R) := hf
  obtain ⟨n, _, _, D, u, pr, k⟩ := (h v).base_local R
  rw [show MatRep.ofChar χ = (MatRep.ofChar ((universalChar W K.toSubgroup T).comp (P.loc v).toMonoidHom)).base R from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [e]; rfl]
  refine ⟨n, _, _, D, u, fun M _ i j _ => ?_, k⟩
  obtain rfl : j = i := Module.ext' _ _ fun r x => (@algebraMap_smul R _ R _ _ M _ i j _ r x).symm
  let _ := Module.compHom M f
  have : IsScalarTower (Iwasawa W (Cl K.toSubgroup T)) R M := .of_algebraMap_smul fun _ _ => rfl
  convert pr M using 1
  have := congrArg ((· ∘ GaloisDataExistence₂.locEquiv P v) '' ·) (GaloisDataExistence₂.local_extend R ((isRep_universalChar W hT).base R) (B.place (P.g v)) M)
  exact (GaloisDataExistence₂.bijOn_comp (GaloisDataExistence₂.locEquiv P v) M).image_eq.symm.trans (this.trans (GaloisDataExistence₂.bijOn_comp _ M).image_eq) |>.trans rfl

theorem IsDets.unique (hT : IsLevel K T) {d'} (h : P.IsDets d) (h' : P.IsDets d') (v) : ∃ c, IsUnit c ∧ ∀ g, d' v g = c * d v g := by
  have := System.zpFinite hT
  obtain ⟨u, e⟩ := Gal.IsDet.unique (h v) (h' v)
  exact ⟨u, u.isUnit, congrFun e⟩

variable (P W) in
theorem exists_isXi (hK : Ground B K) (hT : IsLevel K T) (et : (T \ pPlaces p).Nonempty) (hω : IsBranch ω) (un : Z.UnrOut T ω) :
    ∃ Δ : P.Form W T, P.IsStrictGaloisForm ω Δ := by
  have := System.zpFinite hT
  obtain ⟨w, hw⟩ := et
  exact (Gal.exists_isGal (GaloisDataExistence₂.defect P hK hT hw) (GaloisDataExistence₂.isRep_univ W hT hω un)).imp fun _ h => ⟨w, hw, h⟩

theorem IsStrictGaloisForm.isForm (hK : Ground B K) (hT : IsLevel K T) (hω : IsBranch ω) (un : Z.UnrOut T ω) (h : P.IsStrictGaloisForm ω Δ) : P.IsForm Δ := by
  have := System.zpFinite hT
  obtain ⟨z, hz, h⟩ := h
  refine ⟨fun x i => ?_, fun x i j n _ => ?_⟩
  · obtain ⟨b, hb, e⟩ := GaloisFormGerms.slot h (P.tup x) i
    have co := IsSymbol.cocycle hb (fun g => (hT.1.diff (isLevel_pPlaces _).stable).stable g g.2) hz
    have ik (g : P.G i.1) : Lines.inK K.toSubgroup (B.dec (P.g i.1) g) = P.loc _ g := dif_pos (P.loc _ g).2
    have up (g) : P.tup (Function.update x i g) = Function.update (P.tup x) i (B.dec (P.g i.1) g) :=
      funext (Function.apply_update (fun (i : P.EmbeddingIndex) (g : P.G i.1) => B.dec (P.g i.1) g) x i g)
    simp only [up, e, ik]
    refine ⟨fun g k => funext fun _ => ?_, co.cont.comp (P.loc _).continuous, by simp⟩
    simpa [Matrix.mulVec, dotProduct, univ, show ω (P.loc _ g) = 1 from hω.triv _ (B.place_mem _) _ (B.mem_D.mpr ⟨g, rfl⟩)] using congrFun (co.mul (P.loc _ g) (P.loc _ k)) ()
  · obtain ⟨f, e⟩ := h.alternating
    rw [← Gal.app_single (Δ := Δ), ← Gal.app_single (Δ := Δ), e]
    exact f.map_swap (fun i => .single (P.tup x i) 1) n

theorem IsForm.mul (h : P.IsForm F) (x) : P.IsForm fun g => x * F g := 
  ⟨fun y i => Submodule.smul_mem _ x (h.memCocyclesUpdate y i), fun y i j a b => by rw [h.alt y i j a b, mul_neg]⟩

theorem IsForm.sub (h : P.IsForm F) (k : P.IsForm Δ) : P.IsForm (F - Δ) := 
  ⟨fun y i => sub_mem (h.memCocyclesUpdate y i) (k.memCocyclesUpdate y i), fun y i j a b => by simp only [Pi.sub_apply, h.alt y i j a b, k.alt y i j a b, neg_sub']⟩

theorem IsForm.app_eq_zero' (h : P.IsForm F) {R : Type} [CommRing R]
    (f : Iwasawa W (Cl K.toSubgroup T) →+* R) (e : ∀ x, P.IsComm x → f (F (P.tup x)) = 0) (ne : ∀ v, ∃ g, IsUnit (f (Iwasawa.of W (toCl _ T (P.loc v g))) - 1)) {c : P.Cond R}
    (hc : ∀ v i, Gal.val (c v i) (fun g => f (Iwasawa.of W (toCl _ T (P.loc v g))) - 1) = 0) : Gal.app (f ∘ F) (P.glue c) = 0 := by
  obtain ⟨M, eM, s⟩ := Gal.exists_multilinear (f ∘ F)
  rw [eM]
  refine GaloisDataExistence₂.multi_eq_zero (M.compLinearMap fun i => Finsupp.lmapDomain R R fun s : P.G i.1 => B.dec (P.g i.1) s.1) (F := fun x => f (F (P.tup x)))
    (fun x => by simp [s]; rfl) (fun i => f.toMonoidHom.comp ((Iwasawa.of W).comp ((toCl _ T).comp (P.loc i.1)).toMonoidHom)) (fun i => ne i.1) (fun x i a b => ?_)
    (fun x h => by simp only [e x h, map_zero]) (fun i => c i.1 i.2) fun i => hc i.1 i.2
  simpa [Matrix.mulVec, dotProduct] using congrArg f (congrFun ((h.memCocyclesUpdate x i).mul a b) ())

theorem IsForm.app_eq_zero (h : P.IsForm F) (e : ∀ x, P.IsComm x → F (P.tup x) = 0) {R : Type} [CommRing R]
    (f : Iwasawa W (Cl K.toSubgroup T) →+* R) (ne : ∀ v, ∃ g, IsUnit (f (Iwasawa.of W (toCl _ T (P.loc v g))) - 1)) {c : P.Cond R}
    (hc : ∀ v i, Gal.val (c v i) (fun g => f (Iwasawa.of W (toCl _ T (P.loc v g))) - 1) = 0) : Gal.app (f ∘ F) (P.glue c) = 0 :=
  h.app_eq_zero' f (fun x k => by rw [e x k, map_zero]) ne hc

end Places

end ArtinSoluble.L.CharacterCase
