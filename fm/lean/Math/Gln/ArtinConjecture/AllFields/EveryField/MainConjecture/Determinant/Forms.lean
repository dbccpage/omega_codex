import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
noncomputable section
namespace ArtinAllFields.EF.MC.Det
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
open scoped PowerSeries Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι R R' Γ G H : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Group Γ]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {X S₀ S T : F.Lev}
  [B.Over F.G] {x : MatRep F.G ι R} {v : B.PrimesAboveP F.K} {t : Bool} {j : Blk.Unr p →+* R} {A A' A'' σ : Type} [CommRing A] [CommRing A'] [CommRing A''] [Fintype σ] [DecidableEq σ]

theorem conds_map (a : A →+* A') (b : A' →+* A'') (c : Conds B F ι A) : (c.map a).map b = c.map (b.comp a) := by ext; simp [Conds.map, Form.map]

theorem each_map (a : A →+* A') (c : Conds B F Unit A) : each ι (c.map a) = (each ι c).map a := funext₂ fun v i => Finsupp.ext fun g => by
  classical
  simp [each, Conds.map, Form.map, Form.comp, Finsupp.sum_mapRange_index, map_finsuppSum, Finsupp.single_apply, apply_ite a, Pi.single_apply, -Finsupp.single_mul]

theorem cond_map [TopologicalSpace Γ] {f : R →+* A} {r : MatRep Γ ι R} {c : σ → _} (k : IsCond f r c) (a : A →+* A') : IsCond (a.comp f) r fun i => (c i).map a := by
  refine ⟨fun i => ?_, k.indep.imp fun z u => ?_⟩
  · refine LinearMap.congr_fun (f := formValueLinear ((c i).map a) ∘ₗ cobd (r.map (a.comp f)).lin) (g := 0) ((Pi.basisFun ..).ext fun l => ?_)
    refine .trans (congrArg ((c i).map a).val ?_) ((map_val ..).symm.trans ((congrArg a (k.cycle i (Pi.single l 1))).trans a.map_zero))
    ext; simp [mvec, Pi.single_apply]
  convert u.map a
  rw [a.map_det]; exact congrArg _ (Matrix.ext fun i l => (map_val (c i) a fun g => f ∘ (z l).1 g).symm)

theorem xi_hom {ρ : MatRep F.G ι R} (h : ρ.IsRep R S.set) (ne : (tames S).Nonempty) {f : R →+* A} {c : Conds B F ι A} (k : ∀ v, IsCond f (cpt ρ v) (c v))
    (φ : R →+* R') [IsLocalHom φ] {a : A →+* A'} {f' : R' →+* A'} (e : a.comp f = f'.comp φ) {ρ'} (er : ρ.map φ = ρ') :
    ∃ u, IsUnit u ∧ a (xi f ρ S c) = f' u * xi f' ρ' S (c.map a) := by
  obtain ⟨u, H⟩ := xi_map (B := B) h ne φ
  exact ⟨_, u⁻¹.isUnit, by rw [← er, H _ f' _ (e ▸ fun v => (cond_map (k v) a).cycle), map_xi, e, ← mul_assoc, ← map_mul]; simp⟩

variable (v) in
def lπ : v.K.fixingSubgroup →* (wildLev F).H := asHom fun g => (wildLev F).loc (B.place v.emb) (B.dec v.emb g)

theorem dec_mem (g : v.K.fixingSubgroup) : B.dec v.emb g ∈ (B.place v.emb).D ⊓ F.G := ⟨B.mem_D.2 ⟨_, rfl⟩, (B.loc F.K v.emb g).2⟩
theorem coe_lπ : ⇑(lπ v) = fun g => (wildLev F).loc (B.place v.emb) (B.dec v.emb g.1) :=
  congrArg DFunLike.coe <| asHom_eq <| MonoidHom.mk' (fun g : v.K.fixingSubgroup => (wildLev F).loc (B.place v.emb) (B.dec v.emb g)) fun a b => by
    rw [Subgroup.coe_mul, map_mul, (wildLev F).loc_mul (dec_mem a) (dec_mem b)]
variable (v) in
theorem continuous_lπ : Continuous (lπ v) := by
  rw [coe_lπ]; exact (wildLev F).continuous_loc.comp (((B.dec v.emb).continuous.comp continuous_subtype_val).subtype_mk (dec_mem (v := v)))

variable (X S) in
abbrev toS : X.H →ₜ* S.LevelClassGroup := S.art.comp (X.mapH S le_rfl)
theorem toS_loc (l : X ≤ S) {w} (m : w ∈ X) {g} (h : g ∈ w.D ⊓ F.G) : toS X S (X.loc w g) = S.toCl ⟨g, h.2⟩ :=
  (congrArg S.art (Fld.Lev.levelNormHom_loc _ _ le_rfl m h.2)).trans (S.artin_loc (l m) ⟨g, h.2⟩ h.1)

variable (R) in
abbrev pu (ψ : G →ₜ* H) : Iwasawa R G →+* Iwasawa R H := (push R ψ).toRingHom
instance (ψ : G →ₜ* H) : IsLocalHom (pu R ψ) := isLocal (p := p) (fun g => by simpa using of_sub (R := R) (ψ g)) (by simp)
theorem pu_comp_inc_eq_inc_comp_pu (ψ : G →ₜ* H) : (pu (𝕆 R) ψ).comp (inc R G) = (inc R H).comp (pu R⟦X⟧ ψ) := RingHom.ext fun _ => push_mapCoeff ..
theorem map_pu_utw_eq_utw_comp (ψ : G →ₜ* H) (ε : Γ →* ℤ_[p]ˣ) (π) (x : MatRep Γ ι R) : (universalTwist ε π x).map (pu R⟦X⟧ ψ) = universalTwist ε (ψ.toMonoidHom.comp π) x :=
  MonoidHom.ext fun g => Matrix.ext fun i k => by simp [universalTwist_apply, taut]

section
variable (f : R →+* R') [IsLocalHom f]
variable (G) in
abbrev imap : 𝕀 R G →+* 𝕀 R' G := mapCoeff G (PowerSeries.map f)
instance : IsLocalHom (imap G f) := isLocal (p := p) (fun g => by simpa using of_sub (R := R'⟦X⟧) g) (by simp)
theorem measureRingMap_comp_inc : (measureRingMap f).comp (inc R G) = (inc R' G).comp (imap G f) := RingHom.ext fun _ => by
  simp only [RingHom.comp_apply, measureRingMap, inc, mapCoeff_mapCoeff]; congr 2; exact RingHom.ext (𝕆.map_of f)
theorem universalTwist_map (ε : Γ →* ℤ_[p]ˣ) (π) (x : MatRep Γ ι R) : (universalTwist ε π x).map (imap G f) = universalTwist ε π (x.map f) :=
  MonoidHom.ext fun g => Matrix.ext fun i k => by simp [universalTwist_apply, taut, map_onePow]
theorem small_map (h : Small S x) : Small S (x.map f) :=
  ⟨h.1.localHom f, fun g i k => by simpa [Matrix.one_apply] using map_nonunit f _ (h.2 g i k), h.3⟩
end

variable (t j) in
def Good (x : MatRep F.G ι R) (c : Conds B F ι (𝔸 R (wildLev F).H)) : Prop :=
  ∀ v, IsPos t ((algebraMap R (𝕀 R (wildLev F).H)).comp j) (inc R _) (universalTwist fixingCyclotomicCharacter (lπ v) (cpt x v)) (c v)

variable (h : Small S x) {c : Conds B F ι (𝔸 R (wildLev F).H)}
include h

variable (B t j) in
theorem good : Good t j x fun v => forms B t j v (cpt x v) := fun v =>
  Classical.epsilon_spec ((atEdge h v (continuous_lπ v)).exists_pos _ t _ (ne_two B) (card_half v))

theorem Good.map (k : Good t j x c) (f : R →+* R') [IsLocalHom f] : Good t (f.comp j) (x.map f) (c.map (measureRingMap f)) := fun v => by
  have : IsLocalHom (measureRingMap (G := (wildLev F).H) f) := isLocal (p := p) (fun g => by simpa [measureRingMap] using of_sub (R := 𝕆 R') g) (by simp [measureRingMap])
  have := (k v).map (ne_two B) (atEdge h v (continuous_lπ v)) (imap _ f) (measureRingMap f) (measureRingMap_comp_inc f)
  rw [universalTwist_map, show (imap (wildLev F).H f).comp ((algebraMap R _).comp j) = (algebraMap R' _).comp (f.comp j) from RingHom.ext fun a => by
    simp [IsScalarTower.algebraMap_apply R R⟦X⟧ (𝕀 R _), IsScalarTower.algebraMap_apply R' R'⟦X⟧ (𝕀 R' _)]] at this
  exact this (atEdge (small_map f h) v (continuous_lπ v))

theorem Good.push (k : Good t j x c) (π : S.LevelClassGroup →ₜ* G) (v : B.PrimesAboveP F.K) :
    IsPos t ((algebraMap R _).comp j) (inc R G) (cpt (universalTwist F.ε (π.comp S.toCl).toMonoidHom x) v) (c.map (pu (𝕆 R) (π.comp (toS (wildLev F) S))) v) := by
  have := (k v).map (ne_two B) (atEdge h v (continuous_lπ v)) _ _ (pu_comp_inc_eq_inc_comp_pu (π.comp (toS (wildLev F) S)))
  rw [map_pu_utw_eq_utw_comp, show (pu R⟦X⟧ (π.comp (toS (wildLev F) S))).comp ((algebraMap R _).comp j) = (algebraMap R _).comp j from RingHom.ext fun a => by
    simp [IsScalarTower.algebraMap_apply R R⟦X⟧ (𝕀 R _)]] at this
  rw [cpt_utw_eq_utw_cpt, show (π.comp S.toCl).toMonoidHom.comp (B.loc F.K v.emb).toMonoidHom = (π.comp (toS (wildLev F) S)).toMonoidHom.comp (lπ v) from MonoidHom.ext fun g =>
    congrArg π ((congrArg (toS (wildLev F) S) (congrFun coe_lπ g)).trans (toS_loc (wildLev_le S) (B.place_mem _) (dec_mem g))).symm]
  exact this (atEdge h v ((π.comp (toS (wildLev F) S)).continuous.comp (continuous_lπ v)))

theorem Good.glob (k : Good t j x c) (v : B.PrimesAboveP F.K) :
    IsPos t ((algebraMap R _).comp j) (inc R S.LevelClassGroup) (cpt (universalTwist F.ε S.toCl.toMonoidHom x) v) (c.map (MC.glob (wildLev F) S) v) := k.push h (.id _) v

theorem edge (π : F.G →ₜ* G) (v : B.PrimesAboveP F.K) : AtEdge (inc R G) (cpt (universalTwist F.ε π.toMonoidHom x) v) := by
  rw [cpt_utw_eq_utw_cpt]; exact atEdge h v (π.continuous.comp (B.loc F.K v.emb).continuous)

omit h in
theorem matrix_eq [TopologicalSpace Γ] {f : R →+* A} {r : MatRep Γ ι R} {c : σ → _} (k : IsCond f r c) (φ : R →+* R') [IsLocalHom φ] {a : A →+* A'} {f' : R' →+* A'}
    (e : a.comp f = f'.comp φ) {r'} (er : r.map φ = r') {d : Form Γ ι A} {w : σ → A} (h : d.on f r = ∑ i, w i • (c i).on f r)
    (h' : Spanned f' r' (fun i => (c i).map a) (d.map a)) : (d.map a).on f' r' = ∑ i, a (w i) • ((c i).map a).on f' r' := by
  subst er
  obtain ⟨w', h'⟩ := h'
  obtain ⟨z, u⟩ := k.indep
  suffices w' = a ∘ w by rwa [this] at h'
  refine Matrix.vecMul_injective_of_isUnit (((Matrix.isUnit_iff_isUnit_det _).2 u).map a.mapMatrix) (funext fun l => ?_)
  obtain ⟨z', ez⟩ : ∃ z', ∀ d : Form Γ ι A, (d.map a).on f' (r.map φ) z' = a (d.on f r (z l)) := by
    refine ⟨⟨fun g => φ ∘ (z l).1 g, fun g k => funext fun i => ?_, .pi fun i => ((z l).2.2.map (.proj i)).localHom φ, by simp⟩, fun d => ?_⟩
    · simp only [Function.comp, (z l).2.1, Pi.add_apply, map_add, MatRep.lin_apply, RingHom.map_mulVec]; rfl
    rw [Form.on, Form.on, map_val]; exact congrArg _ (funext₂ fun g i => (RingHom.congr_fun e ((z l).1 g i)).symm)
  simpa [ez, h, Matrix.vecMul, dotProduct] using (congrFun h' z').symm

omit h in
theorem exists_change [TopologicalSpace Γ] {f : R →+* A} {r : MatRep Γ ι R} {c d : σ → _} (k : IsCond f r d) (h : ∀ i, Spanned f r c (d i)) :
    ∃ W : Matrix σ σ A, IsUnit W.det ∧ ∀ i, (d i).on f r = ∑ l, W i l • (c l).on f r := by
  choose W e using h
  obtain ⟨z, u⟩ := k.indep
  refine ⟨.of W, isUnit_of_dvd_unit ⟨(Matrix.of fun i k => (c i).on f r (z k)).det, ?_⟩ u, e⟩
  rw [← Matrix.det_mul]; congr 1; ext; simp [e, Matrix.mul_apply]

theorem Good.xi_eq (k : Good t j x c) (X : F.Lev) : ∃ b, IsUnit b ∧ ∀ T, Small T x →
    xi (inc R T.LevelClassGroup) (universalTwist F.ε T.toCl.toMonoidHom x) T (c.map (MC.glob (wildLev F) T)) = MC.glob X T b * Xi B t j x T := by
  have k₀ := good B t j h
  choose W u e using fun v => exists_change (k v).1 fun i => ((k₀ v).isForm_iff (ne_two B) (atEdge h v (continuous_lπ v))).1 ((k v).form i)
  refine ⟨_, (IsUnit.prod_univ_iff.2 u).map (pu (𝕆 R) ((wildLev F).mapH X le_rfl)), fun T h => ?_⟩
  have eq (b) : MC.glob X T (pu (𝕆 R) ((wildLev F).mapH X le_rfl) b) = MC.glob (wildLev F) T b := (push_push ..).trans <| congrArg (Iwasawa.push _ · b) <|
    ContinuousMonoidHom.ext fun a => congrArg T.art (Fld.Lev.levelNormHom_levelNormHom _ _ _ le_rfl le_rfl (fun _ m => wildLev_le X m.1) a)
  rw [eq, map_prod]; simp only [RingHom.map_det]
  refine MC.xi_change (isRep_universalTwist h.1 (.id _)) h.3 (fun v => (edge h T.toCl v).regular) _ fun v i => matrix_eq (k₀ v).1 _ (pu_comp_inc_eq_inc_comp_pu (toS (wildLev F) T)) ?_ (e v i)
    (((k₀.glob h v).isForm_iff (ne_two B) (edge h T.toCl v)).1 ((k.glob h v).form i))
  rw [map_pu_utw_eq_utw_comp, cpt_utw_eq_utw_cpt]
  exact congrArg (universalTwist fixingCyclotomicCharacter · _) (MonoidHom.ext fun g => (congrArg (toS (wildLev F) T) (congrFun coe_lπ g)).trans (toS_loc (wildLev_le T) (B.place_mem _) (dec_mem g)))

theorem small_one : Small S (1 : MatRep F.G Unit R) := ⟨.one h.1.1, by simp, h.3⟩

theorem Good.each {c : Conds B F Unit _} (k : Good t j (1 : MatRep F.G Unit R) c) (one : ∀ (v : B.PrimesAboveP F.K) g, cpt x v g = 1) : Good t j x (each ι c) := fun v => by
  have gen {Λ A : Type} [CommRing Λ] [IsCNL Λ] [CommRing A] [IsCNL A] {f : Λ →+* A} {j} {r : MatRep v.K.fixingSubgroup Unit Λ} {r' : MatRep _ ι Λ} {c : Conds B F Unit A}
      (k : IsPos t j f r (c v)) (e : AtEdge f r) (e' : AtEdge f r') (eq : ∀ g, r' g = .diagonal fun _ => r g () ()) : IsPos t j f r' (Det.each ι c v) := by
    obtain ⟨z, u⟩ := k.indep
    refine ⟨⟨fun i y => ?_, fun l => ⟨fun g => Pi.single l.2 ((z (l.1, ())).1 g ()), fun g k => ?_,
      (z _).2.2.map (LinearMap.single Λ (fun _ => Λ) l.2 ∘ₗ .proj ()), by simp⟩, ?_⟩, card_half v, fun i => ?_⟩
    · rw [val_each, ← k.cycle (i.1, ()) fun _ => y i.2]; congr 1; ext; simp [eq, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    · simp only [(z _).2.1, MatRep.lin_apply, eq, Matrix.diagonal_mulVec_single, ← Pi.single_add]; simp [Matrix.mulVec, dotProduct]
    · rw [← Matrix.det_submatrix_equiv_self (Equiv.prodPUnit _).symm] at u
      refine isUnit_of_dvd_unit (dvd_of_eq ?_) (IsUnit.prod_univ_iff.2 fun _ : ι => u)
      rw [← Matrix.det_blockDiagonal]; congr 1; ext a b
      by_cases h : a.2 = b.2 <;> simp [Form.on, val_each, Matrix.blockDiagonal_apply, h] <;> simp [Form.val]
    · convert (k.form (i.1, ())).comp (ne_two B) e e' (X := .of fun _ => Pi.single i.2 1) fun g => by ext; rw [eq, Matrix.mul_diagonal]; simp [Matrix.mul_apply, mul_comm]
      rw [Det.each]; congr 1; ext; simp [Pi.single_apply]
  refine gen (k v) (atEdge (small_one h) v (continuous_lπ v)) (atEdge h v (continuous_lπ v)) fun g => Matrix.ext fun i k => ?_
  simp only [Matrix.diagonal_apply, universalTwist_apply, one]; simp [cpt, Matrix.one_apply]

end ArtinAllFields.EF.MC.Det
