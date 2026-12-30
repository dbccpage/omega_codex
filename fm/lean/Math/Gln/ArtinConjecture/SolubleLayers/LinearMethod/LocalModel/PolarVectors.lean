import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ModelCoordinates

noncomputable section
open Filter Topology Function

namespace ArtinSoluble.L.Loc
open C.Rec Matrix

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

namespace LocalModelProperties
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem isCc_extend [Zero R] {e : X → Y} (he : IsOpenEmbedding e) {Φ : X → R} (h : IsLocallyConstant Φ) {S : Set X}
    (hS : ∀ x ∉ S, Φ x = 0) (cl : IsClosed (e '' S)) (c : IsCompact (e '' S)) : IsCc (extend e Φ 0) := by
  have z (y) (hy : y ∉ e '' S) : extend e Φ 0 y = 0 := by
    rcases em (∃ x, e x = y) with ⟨x, rfl⟩ | k
    exacts [(he.injective.extend_apply ..).trans (hS x fun k => hy ⟨x, k, rfl⟩), extend_apply' _ _ _ k]
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro' c cl z⟩
  rcases em (y ∈ e '' S) with ⟨x, -, rfl⟩ | k
  · simpa only [← he.map_nhds_eq, eventually_map, he.injective.extend_apply] using h.eventually_eq x
  · rw [z y k]; exact eventually_of_mem (cl.compl_mem_nhds k) z

theorem isCc_extendByZeroFromUnits [Zero R] {Φ : GL (Fin N) K → R} (h : IsCc Φ) : IsCc (ext0 Φ) := by
  have c := h.compact.image Units.continuous_val
  have := FiniteDimensional.complete ℚ_[p] K
  refine isCc_extend ?_ h.smooth (fun _ => image_eq_zero_of_notMem_tsupport) c.isClosed c
  let _ : NormedRing (Matrix (Fin N) (Fin N) K) := Matrix.linftyOpNormedRing
  exact @Units.isOpenEmbedding_val _ _ (@instHasSummableGeomSeriesOfCompleteSpace _ _
    (inferInstanceAs (CompleteSpace (Fin N → Fin N → K))))

theorem isCc_translate [Zero R] [Group X] [IsTopologicalGroup X] {Φ : X → R} (h : IsCc Φ) (a b : X) :
    IsCc fun x => Φ (a * x * b) :=
  let e := (Homeomorph.mulLeft a).trans (.mulRight b)
  ⟨h.smooth.comp_continuous e.continuous, h.compact.comp_homeomorph e⟩

theorem extendByZeroFromUnits_val {A : Type} [Monoid A] [Zero R] (Φ : Aˣ → R) (g : Aˣ) : ext0 Φ g = Φ g :=
  Units.val_injective.extend_apply ..

theorem extendByZeroFromUnits_of_not_isUnit {A : Type} [Monoid A] [Zero R] (Φ : Aˣ → R) {a : A} (h : ¬ IsUnit a) : ext0 Φ a = 0 :=
  extend_apply' _ _ _ h

theorem extendByZeroFromUnits_eq {A : Type} [Monoid A] [Zero R] {Φ : Aˣ → R} {Ψ : A → R} (h : ∀ g, Φ g = Ψ g)
    (k : ∀ a, ¬ IsUnit a → Ψ a = 0) : ext0 Φ = Ψ := funext fun a => by
  rcases em (IsUnit a) with ⟨g, rfl⟩ | n
  exacts [by rw [extendByZeroFromUnits_val, h], by rw [extendByZeroFromUnits_of_not_isUnit _ n, k a n]]

variable [CommRing R] (G H : Matrix (Fin N) (Fin N) R)

def sub : MvPolynomial (Fin N × Fin N) R →ₐ[R] MvPolynomial (Fin N × Fin N) R :=
  MvPolynomial.aeval fun e => (H.map (MvPolynomial.C (σ := Fin N × Fin N)) * mvPolynomialX (Fin N) (Fin N) R *
    G.map (MvPolynomial.C (σ := Fin N × Fin N))) e.1 e.2

theorem eval_sub (A : Matrix (Fin N) (Fin N) R) (f) :
    (sub G H f).eval (fun e => A e.1 e.2) = f.eval fun e => (H * A * G) e.1 e.2 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [sub]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a e ha => simp only [map_mul, ha]; simp [sub, Matrix.mul_apply]

theorem sub_det [IsDomain R] [Infinite R] :
    sub G H (mvPolynomialX _ _ R).det = (G.det * H.det) • (mvPolynomialX _ _ R).det := MvPolynomial.funext fun x => by
  obtain ⟨A, rfl⟩ : ∃ A : Matrix _ _ R, (fun e => A e.1 e.2) = x := ⟨fun a b => x (a, b), rfl⟩
  simp only [eval_sub, MvPolynomial.smul_eval, RingHom.map_det, mvPolynomialX_mapMatrix_eval, det_mul]; ring

theorem linSubst_rename {ι : Type} [Fintype ι] [DecidableEq ι] (G H : ι → Matrix (Fin N) (Fin N) R) (i f) :
    linSubst (blk G H)ᵀ (MvPolynomial.rename (fun e : Fin N × Fin N => (i, e.2, e.1)) f) =
      MvPolynomial.rename (fun e : Fin N × Fin N => (i, e.2, e.1)) (sub (G i) (H i) f) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun e => ?_) f
  simp [linSubst, sub, blk_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by rw [MvPolynomial.smul_eq_C_mul, map_mul]; ring

end LocalModelProperties

theorem isCc_nebentypusIndicator₂ {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MonoidWithZero R] {J : Subgroup G}
    (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) {ϰ : J →* Rˣ} (hϰ : IsLocallyConstant ϰ) : IsCc (nebentypusIndicator J ϰ) :=
  LocalModelProperties.isCc_extend (X := J) (e := Subtype.val) (S := .univ) ho.isOpenEmbedding_subtypeVal (hϰ.comp fun u => u⁻¹.1) (by simp)
    (by simpa using J.isClosed_of_isOpen ho) (by simpa using hc)

namespace Model
open LocalModelProperties
variable {F : Model 𝔈 K} {s : Bool} {Φ Φ' : GL (Fin N) K → ℂ_[p]}

theorem ok_ext0_num (hΦ : IsCc Φ) (f k) : F.Ok s (ext0 Φ) (F.num s f k) := by
  refine ⟨F.isZeros s, (isCc_extendByZeroFromUnits hΦ).1, (isCc_extendByZeroFromUnits hΦ).2, ?_⟩
  unfold num
  rw [← Finset.prod_fn]
  refine Subring.prod_mem _ fun i _ => ?_
  set S := (𝔈.disc (F.Idx N)).ratOn (F.pt s '' support (ext0 Φ))
  have ne : ∀ x ∈ F.pt s '' support (ext0 Φ), (F.coord s (F.emb (!s, i)) x).det ≠ 0 := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, rfl⟩ := not_imp_comm.1 (extendByZeroFromUnits_of_not_isUnit Φ) ha
    simpa [coord_pt] using det_at_ne _ g
  have mem (r c) : (F.coord s (F.emb (!s, i)) · r c) ∈ S := Disc.hol_le_ratOn (F.coord_mem s _ r c)
  generalize F.coord (N := N) s (F.emb (!s, i)) = A at ne mem
  have ev (A : _ → Matrix (Fin N) (Fin N) ℂ_[p]) (h : ∀ r c, (A · r c) ∈ S) (P : MvPolynomial (Fin N × Fin N) ℂ_[p]) :
      (fun x => P.eval fun e => A x e.1 e.2) ∈ S := by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact Disc.hol_le_ratOn (Disc.const_mem (Subring.mem_top a))
    | add a b ha hb => simp only [map_add]; exact S.add_mem ha hb
    | mul_X a e ha => simp only [map_mul, MvPolynomial.eval_X]; exact S.mul_mem ha (h _ _)
  have d := ev A mem (mvPolynomialX _ _ _).det
  simp only [RingHom.map_det, mvPolynomialX_mapMatrix_eval] at d
  refine S.mul_mem (ev (fun x => (A x)⁻¹) (fun r c => ?_) _) (Disc.zpow_mem_ratOn d ne _)
  convert S.mul_mem (Disc.inv_mem_ratOn d ne) (ev A mem ((mvPolynomialX _ _ _).adjugate r c)) using 1
  ext x
  have := RingHom.map_adjugate (MvPolynomial.eval fun e : _ × _ => A x e.1 e.2) (mvPolynomialX _ _ _)
  rw [mvPolynomialX_mapMatrix_eval] at this
  rw [inv_def, ← this, Ring.inverse_eq_inv]; rfl

theorem pol_add (hΦ : IsCc Φ) (hΦ' : IsCc Φ') (f k) : F.pol s (Φ + Φ') f k = F.pol s Φ f k + F.pol s Φ' f k := by
  rw [pol, show ext0 (Φ + Φ') = ext0 Φ + ext0 Φ' from extendByZeroFromUnits_eq (by simp [extendByZeroFromUnits_val]) fun a n => by simp [extendByZeroFromUnits_of_not_isUnit _ n],
    cls, (ok_ext0_num hΦ f k).add_left (ok_ext0_num hΦ' f k)]; rfl

theorem pol_smul (hΦ : IsCc Φ) (c : ℂ_[p]) (f k) : F.pol s (c • Φ) f k = c • F.pol s Φ f k := by
  rw [pol, show ext0 (c • Φ) = c • ext0 Φ from extendByZeroFromUnits_eq (by simp [extendByZeroFromUnits_val]) fun a n => by simp [extendByZeroFromUnits_of_not_isUnit _ n],
    cls, (ok_ext0_num hΦ f k).smul_left]; rfl

variable (F s) in
theorem pol_multilinear (hΦ : IsCc Φ) (k) :
    ∃ L : MultilinearMap ℂ_[p] (fun _ : Emb p K => MvPolynomial (Fin N × Fin N) ℂ_[p]) (M p (F.Idx N)),
      ∀ f, F.pol s Φ f k = L f := by
  suffices h : ∀ f σ, IsLinearMap ℂ_[p] fun x => F.pol s Φ (update f σ x) k from
    ⟨.mk' (F.pol s Φ · k) (fun f σ => (h f σ).1) fun f σ => (h f σ).2, fun _ => rfl⟩
  intro f σ
  obtain ⟨⟨t, i⟩, rfl⟩ := F.emb.surjective σ
  unfold pol
  obtain rfl | rfl := t.eq_or_eq_not s
  · have e (x) : F.num t (update f (F.emb (t, i)) x) k = F.num t f k := by ext; simp [num]
    simp only [e]
    refine ⟨fun x y => .trans ?_ (map_add ..), fun c x => .trans ?_ (map_smul ..)⟩ <;> refine congrArg _ ?_ <;>
      simp [weightDetPolynomial, Fin.prod_univ_succAbove _ i, add_mul]
  · have e (x) : F.weightDetPolynomial s (update f (F.emb (!s, i)) x) k = F.weightDetPolynomial s f k := by simp [weightDetPolynomial]
    simp only [e]
    refine ⟨fun x y => .trans ?_ (LinearMap.congr_fun ((ok_ext0_num hΦ _ k).add_right (ok_ext0_num hΦ _ k)) _),
      fun c x => .trans ?_ (LinearMap.congr_fun ((ok_ext0_num hΦ _ k).smul_right c) _)⟩ <;>
      refine congrArg (F.cls s (ext0 Φ) · (F.weightDetPolynomial s f k)) (funext fun z => ?_) <;>
      simp [num, Fin.prod_univ_succAbove _ i, add_mul, mul_assoc]

variable (F s) in
theorem prod_sides {R : Type} [CommMonoid R] (f : Emb p K → R) :
    ∏ σ, f σ = (∏ i, f (F.emb (s, i))) * ∏ i, f (F.emb (!s, i)) := by
  rw [← F.emb.prod_comp, Fintype.prod_prod_type]; cases s <;> simp [mul_comm]

theorem pull_pol (hΦ : IsCc Φ) (g h : GL (Fin N) K) (f) {k : Emb p K → ℤ} (hk : ∀ i, N ≤ k (F.emb (s, i))) :
    F.pull g h (F.pol s Φ f k) = (∏ σ, ((at' σ g)⁻¹.det * (at' σ h)⁻¹.det) ^ k σ) •
      F.pol s (fun x => Φ (g * x * h)) (fun σ => sub (at' σ g)⁻¹ (at' σ h)⁻¹ (f σ)) k := by
  obtain ⟨d, hd⟩ : ∃ d : Emb p K → ℂ_[p], ∀ σ, (at' σ g)⁻¹.det * (at' σ h)⁻¹.det = d σ := ⟨_, fun _ => rfl⟩
  have e1 : ext0 (fun x => Φ (g * x * h)) = fun x => ext0 Φ (g.1 * x * h.1) :=
    extendByZeroFromUnits_eq (fun _ => (extendByZeroFromUnits_val Φ _).symm) fun a n => extendByZeroFromUnits_of_not_isUnit _ (by rwa [Units.isUnit_mul_units, Units.isUnit_units_mul])
  have e2 : F.num s f k ∘ 𝔈.lin (F.mulMat g.1 h.1) =
      (∏ i, d (F.emb (!s, i)) ^ k (F.emb (!s, i))) • F.num s (fun σ => sub (at' σ g)⁻¹ (at' σ h)⁻¹ (f σ)) k := by
    ext x
    rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, num, num, ← Finset.prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun i => ?_
    simp only [coord_lin, eval_sub, Matrix.mul_inv_rev, ← hd, det_nonsing_inv, Ring.inverse_eq_inv, det_mul, mul_zpow,
      _root_.inv_zpow', mul_assoc]
    ring
  have e3 : linSubst (blk (fun i => (at' (F.emb (s, i)) g)⁻¹) fun i => (at' (F.emb (s, i)) h)⁻¹)ᵀ (F.weightDetPolynomial s f k) =
      (∏ i, d (F.emb (s, i)) ^ (k (F.emb (s, i)) - N).toNat) • F.weightDetPolynomial s (fun σ => sub (at' σ g)⁻¹ (at' σ h)⁻¹ (f σ)) k := by
    rw [weightDetPolynomial, weightDetPolynomial, map_prod, ← Finset.prod_smul]
    exact Fintype.prod_congr _ _ fun i => by
      rw [linSubst_rename, map_mul, map_pow, sub_det, hd, smul_pow, mul_smul_comm, map_smul]
  rw [pol, pull_cls (ok_ext0_num hΦ f k), ← e1, e2, e3, map_smul, cls, (ok_ext0_num (isCc_translate hΦ g h) _ k).smul_right,
    LinearMap.smul_apply, smul_smul, smul_smul, det_blk, ← Finset.prod_mul_distrib, F.prod_sides s]
  refine congrArg₂ _ (congrArg₂ _ (Fintype.prod_congr _ _ fun i => ?_) (by simp only [hd])) rfl
  rw [hd, ← pow_add, ← zpow_natCast]; congr 1; have := hk i; omega

end Model
end ArtinSoluble.L.Loc
