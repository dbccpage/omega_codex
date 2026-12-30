import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CupProductCommutativity
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KatzKernel.FaceCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Combinatorics
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op.KernelFaceBaseChange
open Ch ArtinAllFields.Cx Lc KernelFaceDefs KernelFaces
open Kron (Site IsTest IsDist)
open KatzKernel (translatePairVertex)
variable {K A R Z k : Type} {p a b N : ℕ} [Fact p.Prime] [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R] [Field k]
  (X : Side p K) {S : Set (Pl K)} {χ : Kˣ →* A}

local instance : LocallyCompactSpace (Mat K N N) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → Af K))
local instance : TotallyDisconnectedSpace (Mat K N N) := inferInstanceAs (TotallyDisconnectedSpace (Fin N → Fin N → Af K))

theorem mem_parabolic_baseChange_iff [Algebra K k] {y : SquareMatrix₁₃ N k} {F : CoordSubspace K N × CoordSubspace K N} : y ∈ parab (EndAndLeviPositions.bc k F.1, EndAndLeviPositions.bc k F.2) ↔ ∀ φ : k →ₗ[K] K, y.map φ ∈ parab F := by
  have e (φ : k →ₗ[K] K) (x) : φ ∘ (y *ᵥ algebraMap K k ∘ x) = y.map φ *ᵥ x := by
    ext i; simp only [Function.comp_apply, mulVec, dotProduct, map_sum, mul_comm (y _ _), ← Algebra.smul_def]; simp [mul_comm]
  refine (Submodule.span_le (p := (EndAndLeviPositions.bc k F.2).comap y.mulVecLin)).trans (Set.forall_mem_image.trans ?_)
  simp only [SetLike.mem_coe, Submodule.mem_comap, EndAndLeviPositions.mem_baseChange_iff₂, mulVecLin_apply, e]
  exact ⟨fun h φ _ m => h m φ, fun h _ m φ => h φ _ m⟩

theorem parab_ann {y : SquareMatrix₁₃ N k} {U U' : CoordSubspace k N} : y ∈ parab (EndAndLeviPositions.ann U, EndAndLeviPositions.ann U') ↔ yᵀ ∈ parab (U', U) := by
  have e (x) : x ∈ U ↔ ∀ f ∈ EndAndLeviPositions.ann U, f ⬝ᵥ x = 0 := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).symm.trans (dotProductEquiv k (Fin N)).surjective.forall
  simp only [parab, Set.mem_setOf_eq, e, EndAndLeviPositions.mem_ann (U := U'), dotProduct_mulVec, vecMul_transpose]
  exact forall₂_comm

theorem stable_iff {F} {y : Mat K N N} : X.Stable S F y ↔ ∀ v ∈ S, ∀ φ : v.adicCompletion K →ₗ[K] K,
    (if v ∈ X.P then (y.map (ev v))ᵀ else y.map (ev v)).map φ ∈ parab (if v ∈ X.P then F.swap else F) := forall₂_congr fun v _ => by
  rw [← mem_parabolic_baseChange_iff, EndAndLeviPositions.loc_eq, EndAndLeviPositions.loc_eq]
  split_ifs
  · rw [EndAndLeviPositions.bc_ann_comm, EndAndLeviPositions.bc_ann_comm]; exact parab_ann
  · rfl

theorem stable_block {F} (c : F ≤ (std K a b, std K a b) ∨ (std K a b, std K a b) ≤ F) {l : LeviMatrix₄ K a b} (h : X.Stable S (pr₁ F.1, pr₁ F.2) l.1)
    (k : X.Stable S (pr₂ F.1, pr₂ F.2) l.2) (z) : X.Stable S F (blockMat X l z) := by
  rw [stable_iff] at h k ⊢
  intro v m φ
  have e (l : SquareMatrix₁₃ a _ × SquareMatrix₁₃ b _) (w) : (tri l w).map φ = tri (l.1.map φ, l.2.map φ) (w.map φ) := by blockwise <;> simp
  specialize h v m φ; specialize k v m φ
  rw [blockMat_eq, ev_splice]
  split_ifs at h k ⊢
  · rw [← transpose_map, transpose_transpose, map_tri, e]; exact KatzKernel.parab_of (c.imp And.symm And.symm) h k
  · rw [map_tri, e]; exact KatzKernel.parab_of c h k

theorem isFull : IsFull (zetaSite N X S χ) := ⟨fun _ => trivial, fun le _ h F k => h F fun v m => k v (le m),
  Set.forall_mem_range.2 fun γ => ⟨(Tr.mvHomeo X γ).bijective, (Units.isUnit _).mul ((Group.isUnit _).map χ)⟩⟩

theorem homeos : Homeos (zetaSite N X S χ) := Set.forall_mem_range.2 fun γ => ⟨Tr.mvHomeo X γ, rfl, fun y h v m => by
  have e (a : GA K N) : ev v a.val.det ≠ 0 := (a.det.isUnit.map (ev v)).ne_zero
  show ev v (X.mvMat γ y).det ≠ 0
  simp only [Side.mvMat, det_mul, map_mul]; exact mul_ne_zero (mul_ne_zero (e _) (h v m)) (e _)⟩

variable (a b S χ) in
abbrev two := both (zetaSite a X S χ) (zetaSite b X S χ)

variable {U : Set (LeviMatrix₄ K a b)} {κ : Set ((Af K)ˣ × (Af K)ˣ) → A} {c c' : LeviKernel₂ K a b A}

def dil (z : (Af K)ˣ × (Af K)ˣ) : LeviMatrix₄ K a b ≃ₜ LeviMatrix₄ K a b := .prodCongr (.smul (mix X.P (z.1⁻¹, z.1))) (.smul (mix X.P (z.2⁻¹, z.2)))

def cenFn (μ : Set (LeviMatrix₄ K a b) → A) (U : Set (LeviMatrix₄ K a b)) (z : (Af K)ˣ × (Af K)ˣ) : A := (eps p X.P A (z.1 ^ (a * a) * z.2 ^ (b * b))⁻¹ : A) * μ (dil X z ⁻¹' U)

theorem cenKer_eq (ι : Z → _) (m : Set Z → A) (s) : cenKer X (fun U => m (ι ⁻¹' U)) c s U = integ m fun z => cenFn X (c s) U (ι z) := rfl

theorem test_dil (t : IsTest (invOn a S ×ˢ invOn b S) U) (z) : IsTest (invOn a S ×ˢ invOn b S) (dil X z ⁻¹' U) :=
  have e {N} {u : (Af K)ˣ} {y} (h : u • y ∈ invOn N S) : y ∈ invOn N S := fun v m z => h v m (by rw [Units.smul_def, det_smul, map_mul, z, mul_zero])
  ⟨(dil X z).isCompact_preimage.2 t.1, t.2.preimage (dil X z).continuous, fun _ m => ⟨e (t.3 m).1, e (t.3 m).2⟩⟩

variable (nil : IsNilpotent (p : A))
include nil

theorem isSch_cenFn_comp [TopologicalSpace Z] [CompactSpace Z] {ι : Z → _} (c : Continuous ι) {O} (t : IsTest O U) (μ : _ → A) : IsSch .univ fun z => cenFn X μ U (ι z) := by
  have k : Continuous fun z : (Af K)ˣ => mix X.P (z⁻¹, z) := by
    simp only [mix_eq]; exact ((continuous_part _).comp continuous_inv).mul (continuous_part _)
  exact ⟨((eps_smooth X.P nil).comp_continuous ((c.fst.pow (a * a)).mul (c.snd.pow (b * b))).inv).comp₂
    (smooth_smul (k.comp c.fst) (k.comp c.snd) t.compact t.isClopen) (·.val * μ ·), .of_compactSpace _, by simp⟩

variable {X}

theorem cen_cochain (h : IsCen p κ) (k : (two a b X S χ).IsCochain c) : (two a b X S χ).IsCochain (cenKer X κ c) := by
  obtain ⟨Z, _, _, _, ι, m, ct, -, d, rfl⟩ := h
  refine ⟨funext fun U => integ_null (by simp [k.nil]) d.empty, fun s _ U U' t t' j => ?_, fun s U _ t j => integ_null (fun z => ?_) d.empty, fun g hg s U _ t => ?_⟩
  · simp only [cenKer_eq, ← integ_add d (isSch_cenFn_comp X nil ct t _) (isSch_cenFn_comp X nil ct t' _)]
    simp only [cenFn, Set.preimage_union, fun z => k.dist s trivial _ _ (test_dil X t z) (test_dil X t' z) (j.preimage _), mul_add]
  · have e {N s y} (u : Af K) (h : y ∈ (zetaSite N X S χ).supp s) : u • y ∈ (zetaSite N X S χ).supp s := fun F sh v m x hx => by
      rw [Matrix.map_smul' _ _ _ (map_mul _), smul_mulVec]; exact Submodule.smul_mem _ _ (h F sh v m x hx)
    exact mul_eq_zero_of_right _ (k.supp s _ trivial (test_dil X t z) (Set.disjoint_left.2 fun y m n => Set.disjoint_left.1 j m ⟨e _ n.1, e _ n.2⟩))
  · obtain ⟨e, he, mp⟩ := (homeos X).both (homeos X) g hg
    rw [cenKer_eq, cenKer_eq, ← smul_eq_mul, ← integ_smul d (isSch_cenFn_comp X nil ct (U := g.2.1 '' U) (he ▸ t.image e mp) _)]
    refine congrArg _ (funext fun z => ?_)
    have cm : Function.Commute (dil X (ι z)).symm g.2.1 := by
      obtain ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩ := hg
      have e {N} (u : (Af K)ˣ) (γ) (y : Mat K N N) : u • X.mvMat γ y = X.mvMat γ (u • y) := by simp only [Side.mvMat, Units.smul_def, Matrix.mul_smul, Matrix.smul_mul]
      exact fun y => Prod.ext (e _ γ y.1) (e _ δ y.2)
    rw [cenFn, cenFn, ← k.sym g hg s _ trivial (test_dil X t _), ← Homeomorph.image_symm, cm.set_image U]
    exact mul_left_comm ..

theorem cen_cob (h : IsCen p κ) {k : LeviKernel₂ K a b A} {s} (e : ∀ U, IsTest (invOn a S ×ˢ invOn b S) U → c s U - c' s U = cob (k · U) s) (t : IsTest (invOn a S ×ˢ invOn b S) U) :
    cenKer X κ c s U - cenKer X κ c' s U = cob (cenKer X κ k · U) s := by
  obtain ⟨Z, _, _, _, ι, m, ct, -, d, rfl⟩ := h
  have sc := isSch_cenFn_comp X nil ct t
  simp only [cenKer_eq, ← integ_sub d (sc _) (sc _), cob_integ d fun t => sc (k t)]
  simp only [cenFn, ← mul_sub, e _ (test_dil X t _), ArtinSoluble.Z.K.cob_mul]

theorem cen_cocycle (h : IsCen p κ) (k : (two a b X S χ).IsCocycle N c) : (two a b X S χ).IsCocycle N (cenKer X κ c) := by
  refine ⟨cen_cochain nil h k.1, fun s l => ?_, fun s U _ t => (cen_cob nil h (c := c) (fun U t => (sub_self _).trans (k.closed s U trivial t).symm) t).symm.trans (sub_self _)⟩
  obtain ⟨Z, _, _, _, ι, m, -, -, d, rfl⟩ := h
  exact funext fun U => integ_null (by simp [k.deg s l]) d.empty

omit nil

variable (a b X S χ) in
def mixed : Site (Kx (a + b) (a + b) K) (LeviMatrix₄ K a b) A := ⟨fun _ => True, invOn a S ×ˢ invOn b S, fun s => (two a b X S χ).supp (s.map faceLeviKernelPair),
  (fun γ => (translatePairVertex γ, mvL X γ, X.orientationGenerator A (X.emb (lv₁ γ).1) (X.emb (lv₁ γ).2) * χ ((lv₁ γ).1.det / (lv₁ γ).2.det) *
    (X.orientationGenerator A (X.emb (lv₂ γ).1) (X.emb (lv₂ γ).2) * χ ((lv₂ γ).1.det / (lv₂ γ).2.det)))) '' PP K a b⟩

variable (S χ) in
theorem isFam {T} (h : IsRadTrace X T) : IsFam (parSite a b X S χ) (mixed a b X S χ) id fun s => alongRad X T (s.map Vx.g) where
  face a le := ⟨fun v m => a v (le m), trivial⟩
  ker s := isKer_slice (isClosedEmbedding_blockMat X) (h.dist _) (h.smooth _) fun y z k => by
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> exact fun v m z => k v m (by simp only [det_blockMat, map_mul, z, mul_zero, zero_mul])
  supp s al ne t le u _ U _ j y _ m := by
    refine (congrArg (T _ y) (Set.eq_empty_of_forall_notMem (s := blockMat X y ⁻¹' U) fun z hz => Set.disjoint_left.1 j hz fun F sh => ?_)).trans (h.dist _ y).empty
    obtain ⟨v, hv⟩ := s.exists_mem_of_ne_nil ne
    refine stable_block X (v.chain.total (sh v hv) (al v hv)) (m.1 _ ?_) (m.2 _ ?_) z <;> simp only [Shares, List.forall_mem_map] <;> exact fun v m => ⟨F, sh v (le m), rfl⟩
  sym := by
    rintro _ ⟨γ, m, rfl⟩
    have f {N} (γ) := (isFull (N := N) (S := S) (χ := χ) X).sym _ ⟨γ, rfl⟩
    obtain ⟨r, e⟩ : X.orientationGenerator A (X.emb γ.1) (X.emb γ.2) ∣ X.orientationGenerator A (X.emb (lv₁ γ).1) (X.emb (lv₁ γ).2) * X.orientationGenerator A (X.emb (lv₂ γ).1) (X.emb (lv₂ γ).2) := Units.coe_dvd
    refine ⟨_, ⟨γ, m, rfl⟩, (f (lv₁ γ)).1.2.prodMap (f (lv₂ γ)).1.2, (f (lv₁ γ)).2.mul (f (lv₂ γ)).2, r, ?_, fun s _ => ⟨fun _ _ => rfl, fun U y t => ?_⟩⟩ <;> dsimp only
    · rw [mul_right_comm, ← e, det_parts m.1, det_parts m.2, mul_div_mul_comm, map_mul]; exact mul_mul_mul_comm ..
    · apply IsUnit.mul_left_cancel (a := X.orientationGenerator A (X.emb γ.1) (X.emb γ.2)) (Units.isUnit _)
      rw [← mul_assoc, ← e]
      refine .trans ?_ (h.eqv _ m.1 _ m.2 (s.map Vx.g) y U t.univ)
      simp only [List.map_map]; rfl

def lk (f : GeneralLinearOver K (a + b) → GeneralLinearOver K a × GeneralLinearOver K b) (v : Kx (a + b) (a + b) K) : Kx a a K × Kx b b K :=
  (v.map (fun g => ((f g.1).1, (f g.2).1)) (pr₁.prodMap pr₁), v.map (fun g => ((f g.1).2, (f g.2).2)) (pr₂.prodMap pr₂))

variable {f : GeneralLinearOver K (a + b) → GeneralLinearOver K a × GeneralLinearOver K b}

theorem lk_mvx_eq_map (e : ∀ γ ∈ par (std K a b), ∀ g, f (γ * g) = (parts γ).2 * f g) {γ} (m : γ ∈ PP K a b) (v) : lk f (translatePairVertex γ v) = (lk f v).map (translatePairVertex (lv₁ γ)) (translatePairVertex (lv₂ γ)) := by
  have := KatzKernel.leviKx_mvx_eq_map m v
  refine Prod.ext (Vx.ext ?_ (congrArg (·.1.fl) this :)) (Vx.ext ?_ (congrArg (·.2.fl) this :)) <;> simp [lk, e _ m.1, e _ m.2, lv₁, lv₂]

variable {c : Ker (a + b) (a + b) K A} {c₁ : Ker a a K A} {c₂ : Ker b b K A} (h : IsFace X S χ κ c c₁ c₂) (h₁ : (zetaSite a X S χ).IsCocycle (dimX K a) c₁)
  (h₂ : (zetaSite b X S χ).IsCocycle (dimX K b) c₂)
include nil h h₁ h₂

theorem face_op (e : ∀ γ ∈ par (std K a b), ∀ g, f (γ * g) = (parts γ).2 * f g) : ∃ T, IsRadTrace X T ∧
    (parSite a b X S χ).IsExact (c - cupIntegral (2 * (deg K * a * b)) (lk f) (cenKer X κ (opCup (dimX K a) c₁ c₂)) fun s => alongRad X T (s.map Vx.g)) := by
  obtain ⟨ce, T, hT, ex⟩ := h
  obtain ⟨k, hk, E⟩ := cup_comm (isFull X) (isFull X) (homeos X) (homeos X) h₁ h₂ (((X.even_deg.mul_right a).mul_right a).mul_right _)
  have co := cen_cocycle nil ce (cocycle_both (isFull X) (isFull X) h₁ h₂)
  have := exact_two (S := mixed a b X S χ) (c' := cenKer X κ (opCup (dimX K a) c₁ c₂)) (fun i => lk (cond i frame f)) co
    ⟨_, cen_cochain nil ce hk, fun s U _ => cen_cob nil ce fun U => E s U trivial⟩ (fun _ => trivial) rfl (fun s r le y m => ?_) ?_
  · refine ⟨T, hT, exact_trans ex (fam_exact (isFam S χ hT) (fun s U y _ t => ?_) (fun _ => (co.dist _ trivial).empty) this)⟩
    exact (ArtinSoluble.Z.K.cob_map _ (T · y _) s).symm.trans (hT.closed _ y _ (slice_test (isClosedEmbedding_blockMat X) t y))
  · refine ⟨fun F sh => m.1 F ?_, fun F sh => m.2 F ?_⟩ <;> simp only [Shares, List.forall_mem_map] at sh ⊢ <;> exact fun v m => sh _ (le v m)
  · rintro _ ⟨γ, m, rfl⟩
    exact ⟨_, ⟨_, ⟨lv₁ γ, rfl⟩, _, ⟨lv₂ γ, rfl⟩, rfl⟩, Bool.forall_bool.2 ⟨lk_mvx_eq_map e m, KatzKernel.leviKx_mvx_eq_map m⟩⟩

theorem _root_.ArtinAllFields.EF.Op.IsFace.map (φ : A →+* R) : IsFace X S (φ.toMonoidHom.comp χ) (φ ∘ κ) (φ ∘ c ·) (φ ∘ c₁ ·) (φ ∘ c₂ ·) := by
  have co := cen_cocycle nil h.cen (cocycle_both (isFull X) (isFull X) h₁ h₂)
  obtain ⟨⟨Z, _, cp, t2, ι, m, ct, w, d, rfl⟩, T, hT, k, hk, ex⟩ := h
  have := ArtinSoluble.PComplete.of_isNilpotent (map_natCast φ p ▸ nil.map φ)
  have ep (x) : (eps p X.P R x : R) = φ (eps p X.P A x) := RingHom.congr_fun ((padicIntHom_unique (algebraMap ℤ_[p] R)).trans (padicIntHom_unique (φ.comp (algebraMap _ A))).symm) _
  have ori {N} (a a' : GA K N) : X.orientationGenerator R a a' = φ (X.orientationGenerator A a a') := ep _
  refine ⟨⟨Z, _, cp, t2, ι, _, ct, w, d.map φ.toAddMonoidHom, rfl⟩, fun s y V => φ (T s y V),
    ⟨fun s l => by ext; simp [hT.deg s l], fun s y => (hT.dist s y).map φ.toAddMonoidHom, fun s V a => (hT.smooth s V a).comp φ,
      fun s y V a => by rw [← ArtinSoluble.Z.K.map_cob φ, hT.closed s y V a, map_zero], fun s y V z a b => congrArg φ (hT.tame s y V z a b),
      fun γ a δ b s y U t => by simp only [alongRad, ori, ← φ.map_mul]; exact congrArg φ (hT.eqv γ a δ b s y U t),
      by rw [← φ.map_one, ← hT.period]; exact (Kron.map_kuhn _ _ φ).symm⟩,
    fun s U => φ (k s U), ⟨by ext; simp [hk.nil], fun s o => (hk.dist s o).map φ.toAddMonoidHom, fun s U a b d => by rw [hk.supp s U a b d, map_zero], ?_⟩, fun s U a t => ?_⟩
  · rintro _ ⟨γ, m, rfl⟩ s U a t
    rw [← hk.sym _ ⟨γ, m, rfl⟩ s U a t]; simp only [ori, φ.map_mul]; rfl
  rw [← ArtinSoluble.Z.K.map_cob φ, ← ex s U a t]
  simp only [Pi.sub_apply, map_sub]
  refine congrArg _ (integ_ring φ (co.dist _ trivial) (((isFam S χ hT).ker _).sch U t) fun W t => ?_)
  refine .trans (congrArg (integ fun U => φ (m U)) (funext fun z => ?_ : (fun z => cenFn X _ W (ι z)) = _)) (integ_ring φ d (isSch_cenFn_comp X nil ct t _) fun _ _ => rfl)
  rw [cenFn, cenFn, φ.map_mul, ep]
  exact congrArg _ (integ_ring φ (h₁.dist _ trivial) ((isKer_prod (h₂.dist _ trivial) _).sch _ (test_dil X t _)) fun _ _ => rfl)

end ArtinAllFields.EF.Op.KernelFaceBaseChange
