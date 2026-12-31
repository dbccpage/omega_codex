import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.Cellwise
noncomputable section
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.O
open Ch ArtinAllFields.Cx Lc Function
open Kron (IsTest IsDist)
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L R W W₀ G G₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup W] [Module R W] [AddCommGroup W₀] [Module R W₀] [Group G] [MulSemiringAction G L] [Group G₀] [MulSemiringAction G₀ K]
  {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G} {la : (Af L)ˣ → R}
  {π : Submodule R (GA L N → W)} {π₀ : Submodule R (GA K N → W₀)} {m : Module.End R W} {r : W →ₗ[R] W₀} {φ : GA L N → W}

theorem killed (ch : (p : R) = 0) (w : W) : p • w = 0 := by rw [← Nat.cast_smul_eq_nsmul R, ch, zero_smul]

theorem mem_off {x : GA L N} : x ∈ (cong p L N).map (part Sᶜ) ↔ x ∈ cong p L N ∧ part S x = 1 :=
  ⟨by rintro ⟨u, a, rfl⟩; exact ⟨part_mem_cong _ a, Cv.part_off u⟩, fun a => ⟨x, a.1, Cv.off_eq a.2⟩⟩

variable (p N) in
theorem exists_quot (e : below i ⁻¹' T = S) : ∃ j : GA K N ⧸ (cong p K N).map (part Tᶜ) → GA L N ⧸ (cong p L N).map (part Sᶜ),
    Injective j ∧ ∀ x, j (QuotientGroup.mk x) = QuotientGroup.mk (adelicGeneralLinearMap i x) := by
  have k (x y : GA K N) : (QuotientGroup.mk (adelicGeneralLinearMap i x) : _ ⧸ (cong p L N).map (part Sᶜ)) = QuotientGroup.mk (adelicGeneralLinearMap i y) ↔
      (QuotientGroup.mk x : _ ⧸ (cong p K N).map (part Tᶜ)) = QuotientGroup.mk y := by
    rw [QuotientGroup.eq, QuotientGroup.eq, mem_off, mem_off, ← map_inv, ← map_mul, adelicGeneralLinearMap_mem_cong, ← e, ← adelicGeneralLinearMap_part,
      map_eq_one_iff _ (isClosedEmbedding_adelicGeneralLinearMap i).injective]
  exact ⟨fun x => QuotientGroup.mk (adelicGeneralLinearMap i x.out), fun x y e => by simpa using (k ..).1 e, fun x => (k ..).2 (by simp)⟩

theorem term_map (ch : (p : R) = 0) (s : below i ⁻¹' X.P = Y.P) (e : below i ⁻¹' T = S) (a x : GA K N) (y : Mat K N N) :
    Cv.term Y S stdTest la (adelicGeneralLinearMap i a) (y.map (finiteAdeleEmbeddingMap i)) (adelicGeneralLinearMap i x) = Cv.term X T stdTest (la ∘ ideleMap i) a y x := by
  have v (a : GA K N) : (adelicGeneralLinearMap i a).val = a.val.map (finiteAdeleEmbeddingMap i) := rfl
  have d (y : Mat K N N) : idem S • y.map (finiteAdeleEmbeddingMap i) = (idem T • y).map (finiteAdeleEmbeddingMap i) := Matrix.ext fun _ _ => by simp [finiteAdeleEmbeddingMap_idem, e]
  have t (y : Mat K N N) : stdTest (idem Sᶜ • y.map (finiteAdeleEmbeddingMap i)) = (stdTest (idem Tᶜ • y) : R) :=
    if_congr (forall₂_congr fun _ _ => .trans (by simp [finiteAdeleEmbeddingMap_idem, e]) (finiteAdeleEmbeddingMap_mem_ints_iff i)) rfl rfl
  simp only [Cv.term, EquivariantOperator.orientation_eq_one₂ ch, cls_adelicGeneralLinearMap s, ← map_div (ideleMap _), ← map_inv, v, ← Matrix.map_mul, d, t, comp_apply]
  exact if_congr (Matrix.map_injective (isClosedEmbedding_finiteAdeleEmbeddingMap i).injective).eq_iff rfl rfl

theorem operatorLattice_eq_smul_cong {a x : GA L N} {y} (n : Cv.term Y S stdTest la a y x ≠ 0) (j) :
    Y.zetaLattice S (cong p L N) j (a, y) = (a * part S (x⁻¹ * Y.emb j.g)) • (cong p L N : Set (GA L N)) := by
  have e : idem S • x.val = idem S • (y * a.val) := by_contra fun k => n (if_neg k)
  refine Set.ext ((mul_left_surjective a).forall.2 fun w => exists_congr fun u => and_congr_right fun _ => ?_)
  have k : idem S • (y * (a * w).val) = idem S • (x * w).val := by rw [Units.val_mul, ← mul_assoc, ← smul_mul_assoc, ← e, smul_mul_assoc, Units.val_mul]
  have s (b c : GA L N) : b = c ↔ part S c = part S b ∧ part Sᶜ c = part Sᶜ b :=
    ⟨by simp +contextual, fun e => by rw [← part_mul_compl S c, e.1, e.2, part_mul_compl]⟩
  refine .trans ?_ (s _ _).symm
  dsimp only
  rw [k, ← part_eq_iff]; simp [part_part, mul_assoc, eq_inv_mul_iff_mul_eq]

variable (h : IsLayer X T Y S i σ)
include h

theorem fix : (gal L σ).comp i = i := RingHom.ext fun x => (h.fixed.range _).1 ⟨x, rfl⟩ ⟨σ, Subgroup.mem_zpowers _⟩

theorem mat_fixed (y : Mat L N N) : (∃ x : Mat K N N, x.map (finiteAdeleEmbeddingMap i) = y) → y.map (finiteAdeleEmbeddingMap (gal L σ)) = y := by
  rintro ⟨x, rfl⟩; rw [Matrix.map_map, ← RingHom.coe_comp, ← finiteAdeleEmbeddingMap_comp, fix h]

theorem res_mem (mem : ∀ φ ∈ π, r ∘ φ ∘ adelicGeneralLinearMap i ∈ π₀) : φ ∈ coef S (cong p L N) π → r ∘ φ ∘ adelicGeneralLinearMap i ∈ coef T (cong p K N) π₀ := fun ⟨a, b, c, C, k, o⟩ => by
  have co := isClosedEmbedding_adelicGeneralLinearMap (N := N) i
  refine ⟨fun x => ?_, fun u hu x => ?_, ((co.continuous.tendsto' 1 1 (map_one _)).eventually c).mono fun x e a => by simp only [comp, map_mul, e],
    _, co.isCompact_preimage k, fun a n => (congrArg r (o _ (by simpa [adelicGeneralLinearMap_part, h.places] using n))).trans r.map_zero⟩
  · simpa only [comp_def, map_mul, adelicGeneralLinearMap_part, h.places] using mem _ (a (adelicGeneralLinearMap i x))
  · simp only [comp, map_mul, adelicGeneralLinearMap_part, Set.preimage_compl, h.places, b _ ((adelicGeneralLinearMap_mem_cong _).2 hu)]

variable (c : Ctx G Y S la) (hr : ∀ w, r (m w) = r w)
include c hr

theorem integral_brauerQuotient (om : m ^ p = 1) {F : Mat L N N → W} (s : IsSch (Ab.invs N S) F) (eqv : ∀ y : Mat L N N, F (y.map (finiteAdeleEmbeddingMap (gal L σ))) = m (F y)) {v : R}
    {μ : Set (Mat L N N) → R} {μ₀ : Set (Mat K N N) → R} (d : IsDist (Ab.invs N S) μ) (d₀ : IsDist (Ab.invs N T) μ₀)
    (inv : ∀ U, IsTest (Ab.invs N S) U → μ ((·.map (finiteAdeleEmbeddingMap (gal L σ))) '' U) = μ U)
    (lead : ∀ U, IsTest (Ab.invs N S) U → (·.map (finiteAdeleEmbeddingMap (gal L σ))) '' U = U → μ U = v * μ₀ ((·.map (finiteAdeleEmbeddingMap i)) ⁻¹' U)) :
    r (integ μ F) = v • integ μ₀ fun y => r (F (y.map (finiteAdeleEmbeddingMap i))) := by
  have s₀ : IsSch (Ab.invs N T) fun y : Mat K N N => F (y.map (finiteAdeleEmbeddingMap i)) :=
    (s.precomp (isClosedEmbedding_finiteAdeleEmbeddingMap i).matrix_map).mono fun y => (map_finiteAdeleEmbeddingMap_mem_invs_iff h.places y).1
  have mi : Injective m := ((Module.End.isUnit_iff m).1 (.of_pow_eq_one om (NeZero.ne p))).1
  have im (w) : (·.map (finiteAdeleEmbeddingMap (gal L σ))) '' (F ⁻¹' {w}) = F ⁻¹' {m w} :=
    (Set.eq_preimage_iff_image_eq (EquivariantOperator.mat_bij σ)).1 (Set.ext fun y => by simp [eqv, mi.eq_iff])
  have fin (ν : Set (Mat L N N) → R) (z : ν ∅ = 0) : (support fun w => ν (F ⁻¹' {w}) • w).Finite :=
    s.finite.subset (support_subset_iff'.2 fun w n => by rw [Set.preimage_singleton_eq_empty.2 n, z, zero_smul])
  rw [integ_map d₀ s₀]
  refine (map_finsum r (fin μ d.empty)).trans (.trans ?_ (map_finsum (v • r) (fin (fun U => μ₀ ((·.map (finiteAdeleEmbeddingMap i)) ⁻¹' U)) d₀.empty)).symm)
  rw [finsum_fixed (killed c.ch) m (by rw [← Module.End.coe_pow, om]; rfl) (g := fun w => r (μ (F ⁻¹' {w}) • w))
    ((fin μ d.empty).subset (support_comp_subset r.map_zero _)) ?_ (Subtype.val_injective (p := fun w => m w = w)) (by simp),
    finsum_subtype_eq_finsum_cond (f := fun w => r (μ (F ⁻¹' {w}) • w))]
  · refine finsum_congr fun w => ?_
    by_cases z : w = 0; simp [z]
    by_cases e : m w = w
    · rw [lead _ (s.fibre z) (by rw [im, e])]; simp [e, smul_smul, mul_comm]
    rw [Set.eq_empty_of_forall_notMem (s := (Matrix.map · (finiteAdeleEmbeddingMap i)) ⁻¹' (F ⁻¹' {w})) fun y (k : F _ = w) => e (by rw [← k, ← eqv, mat_fixed h _ ⟨y, rfl⟩])]
    simp [e, d₀.empty]
  · intro w
    by_cases z : w = 0; simp [z]
    simp only [map_smul, hr, ← im, inv _ (s.fibre z)]

variable (inv : ∀ x, la (ideleMap (gal L σ) x) = la x) (hφ : φ ∈ coef S (cong p L N) π) (fφ : galFn σ m φ = φ)
include inv hφ fφ

theorem zker_finiteAdeleEmbeddingMap_eq (a) (y : Mat K N N) : r (Y.zetaKernel S (cong p L N) stdTest la φ (adelicGeneralLinearMap i a, y.map (finiteAdeleEmbeddingMap i))) =
    X.zetaKernel T (cong p K N) stdTest (la ∘ ideleMap i) (r ∘ φ ∘ adelicGeneralLinearMap i) (a, y) := by
  have st := (Side.isStdZ (X := Y) (N := N) (c := 0) c.lev.1 (c.ch ▸ .zero) ⟨⟨rfl, fun _ _ => .zero, by simp, by simp⟩, fun _ _ => rfl, by simp⟩ c.cl).inv
  let g (x) := Cv.term Y S stdTest la (adelicGeneralLinearMap i a) (y.map (finiteAdeleEmbeddingMap i)) x • φ x
  have out := Cv.out_eq (f := g) (S := S) (U := cong p L N) fun u hu x =>
    congrArg₂ (· • ·) (Cv.term_inv Y c.lev.1 c.cl.unram isLv_congruence_group (fun u hu y => by simpa using st 1 (one_mem _) u hu y) _ _ u hu x) (hφ.2.1 u hu x)
  obtain ⟨C, k, o⟩ := hφ.2.2.2
  have fin : (support fun x : GA L N ⧸ (cong p L N).map (part Sᶜ) => g x.out).Finite :=
    (Cv.fin_cosets isLv_congruence_group k (idem S • (y.map (finiteAdeleEmbeddingMap i) * (adelicGeneralLinearMap i a).val))).subset fun x n =>
      ⟨by_contra fun k => left_ne_zero_of_smul n (if_neg k), by_contra fun k => right_ne_zero_of_smul n (o _ k)⟩
  obtain ⟨j, inj, hj⟩ := exists_quot p N h.places
  choose θ _ hθ using fun τ : G => exists_quot p N (h.up.stable τ)
  have it (n : ℕ) : (θ σ)^[n] = θ (σ ^ n) := by
    induction n with
    | zero => exact funext (QuotientGroup.forall_mk.2 (by simp [hθ]))
    | succ n ih => exact funext (QuotientGroup.forall_mk.2 (by simp [ih, hθ, EquivariantOperator.adelicGeneralLinearMap_galois_mul, pow_succ]))
  rw [Cv.zetaKernel_eq_finsum, Cv.zetaKernel_eq_finsum]
  refine (map_finsum r fin).trans ((finsum_fixed (killed c.ch) (θ σ) ?_ (g := fun x => r (g x.out)) (fin.subset (support_comp_subset r.map_zero _))
    (QuotientGroup.forall_mk.2 fun x => ?_) inj fun x => ⟨?_, fun e => ?_⟩).trans (finsum_congr fun x => ?_))
  · rw [it, orderOf_dvd_iff_pow_eq_one.1 h.order.dvd, ← pow_zero σ, ← it]; rfl
  · have t := term_map (la := la) c.ch (h.up.side σ) (h.up.stable σ) (adelicGeneralLinearMap i a) x (y.map (finiteAdeleEmbeddingMap i))
    rw [← adelicGeneralLinearMap_comp, fix h, mat_fixed h _ ⟨y, rfl⟩, show la ∘ ideleMap (gal L σ) = la from funext inv] at t
    simp only [hθ, out]
    simp only [g, t, map_smul]
    rw [← congrFun fφ (adelicGeneralLinearMap _ x)]; simp [galFn, hr, EquivariantOperator.adelicGeneralLinearMap_galois_mul]
  · rintro ⟨x, rfl⟩; rw [← QuotientGroup.out_eq' x, hj, hθ, ← adelicGeneralLinearMap_comp, fix h]
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have all (τ : Subgroup.zpowers σ) : x⁻¹ * adelicGeneralLinearMap (gal L τ.1) x ∈ cong p L N ∧ part S (x⁻¹ * adelicGeneralLinearMap (gal L τ.1) x) = 1 := by
      obtain ⟨n, k⟩ := (orderOf_pos_iff.1 (h.order ▸ NeZero.pos p)).mem_powers_iff_mem_zpowers.2 τ.2
      rw [← mem_off, ← QuotientGroup.eq, ← hθ, ← k, ← it, iterate_fixed e]
    obtain ⟨b, hb⟩ := h.fixed.lattice T h.places h.unram (a := x) fun τ => cong_anti (one_dvd p) (part_mem_cong _ (all τ).1)
    obtain ⟨a, ha⟩ := (h.fixed.ga (part S x)).2 fun τ => (EquivariantOperator.part_adelicGeneralLinearMap_galois τ.1 h.up x).1.symm.trans (.symm (by simpa [inv_mul_eq_one] using (all τ).2))
    refine ⟨QuotientGroup.mk (a * part Tᶜ b), ?_⟩
    rw [hj, eq_comm, QuotientGroup.eq, map_mul, ha, adelicGeneralLinearMap_part, Set.preimage_compl, h.places]
    exact ⟨_, part_mem_cong_of_tame (T := Sᶜ) (fun v n w => n (h.up.wild w)) hb, ga_ext fun v => by by_cases n : v ∈ S <;> simp [n]⟩
  · rw [← congrArg j (QuotientGroup.out_eq' x), hj, out]
    simp only [g, map_smul, term_map c.ch h.side h.places, comp_apply]

variable {f f₀ u A H} (a : IsFundamentalStaircase (N := N) (G₀ := G₀) Y i σ f f₀ u A H)
include a

theorem coefficient_brauerQuotient (s t : List (SubspaceFlagVertex K N)) (b) (y : Mat K N N) :
    r (co Y S la (A 0) φ (s.map fun j => (vertexEmbeddingMap i j, 1)) (t.map (vertexEmbeddingMap i)) (adelicGeneralLinearMap i b, y.map (finiteAdeleEmbeddingMap i))) =
      (u.val : R) • co X T (la ∘ ideleMap i) (fun a t => f₀ a t) (r ∘ φ ∘ adelicGeneralLinearMap i) (s.map (·, 1)) t (b, y) := by
  simp only [co, Pl.coef, map_zsmul, zker_finiteAdeleEmbeddingMap_eq h c hr inv hφ fφ]
  by_cases! n : ∀ x, Cv.term X T stdTest (la ∘ ideleMap i) b y x = 0
  · simp [Cv.zetaKernel_eq_finsum, n]
  obtain ⟨x, n⟩ := n
  rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul, smul_smul]
  refine smul_mod c.ch _ ?_
  have := a.lead (s.map fun j => b * part T (x⁻¹ * X.emb j.g)) t
  have g (j : SubspaceFlagVertex K N) : (vertexEmbeddingMap i j).g = generalLinearEmbeddingMap i j.g := rfl
  simpa [comp_def, operatorLattice_eq_smul_cong n, operatorLattice_eq_smul_cong ((term_map c.ch h.side h.places b x y).trans_ne n), adelicGeneralLinearMap_part, h.places, adelicGeneralLinearMap_emb h.side, g] using this

theorem operator_brauerQuotient (c₀ : Ctx G₀ X T (la ∘ ideleMap i)) (om : m ^ p = 1) (mem : ∀ φ ∈ π, galFn σ m φ ∈ π) (mem₀ : ∀ φ ∈ π, r ∘ φ ∘ adelicGeneralLinearMap i ∈ π₀)
    {g} (hg : dimX K N = g + 1) {e₀ : EqKer N K R G₀} {e v B H'} (hf₀ : IsEqFund X f₀) (pe : e₀ ∈ preKer X T) (b : IsKernelStaircase Y S i σ e e₀ v B H')
    (β : (Tgt Y S π).Ch →ₗ[R] (Tgt X T π₀).Ch) (β₁ : ∀ x, β (Sys.map _ _ (vertexEmbeddingMap (gal L σ)) (galFn σ m) x) = β x)
    (β₂ : ∀ s, ∀ φ ∈ coef S (cong p L N) π, β (Sys.of _ (List.map (vertexEmbeddingMap i) s) φ) = Sys.of _ s (r ∘ φ ∘ adelicGeneralLinearMap i)) (s : List (SubspaceFlagVertex K N)) :
    β (op Y S π la g g (A 0) B (Sys.of _ (s.map fun j => (vertexEmbeddingMap i j, 1)) φ)) =
      (u.val * v) • op X T π₀ (la ∘ ideleMap i) g g (fun a t => f₀ a t) e₀ (Sys.of _ (s.map (·, 1)) (r ∘ φ ∘ adelicGeneralLinearMap i)) := by
  have pa : A 0 ∈ preFam Y g := by have := a.preA 0; rwa [hg] at this
  have pf := fund_mem hf₀
  rw [hg, Nat.add_sub_cancel] at pf
  have hφ₀ := res_mem h mem₀ hφ
  have vx (s : List (SubspaceFlagVertex K N)) : (s.map fun j => (vertexEmbeddingMap i j, (1 : G))).map (galoisActVertex σ) = (s.map fun j => (vertexEmbeddingMap i j, (1 : G))).map (·.1, σ) := by
    simp [galoisActVertex, ← vertexEmbeddingMap_comp, fix h]
  rw [c.map_op hφ pa b.preB, ← LinearMap.lsmul_apply (u.val * v), c₀.map_op hφ₀ pf pe]
  refine .trans (diag_congr _ (fun s w => ?_) s) (diag_congr _ (fun _ _ => rfl) s).symm
  have cg := c.co_gal hφ inv m a.invA (s.map fun j => (vertexEmbeddingMap i j, 1))
  rw [fφ, vx, co_strict (a.strict 0)] at cg
  have mx := c.co_mem hφ pa (s.map fun j => (vertexEmbeddingMap i j, 1))
  have mx₀ := c₀.co_mem hφ₀ pf (s.map (·, 1))
  rw [sum_fixed h (killed c.ch)]
  rotate_left
  · exact fun γ t => congrArg β (c.cell_inv hφ pa b.preB g _ _ γ t)
  · exact Pl.map_mem_fins (c.cell_fin hφ pa b.preB g _ _) (fun _ => β) fun _ => β.map_zero
  · intro t
    rw [← cell_strict b.strict σ, ← vx, c.cell_gal mem b.preB (fun s U l => low_inv b s U (by omega)) (mx t) (cg t), β₁]
  refine congrArg _ (funext fun t => ?_)
  have ez' := fun c => Shuffle.ez_list_map_map (M := (Tgt X T π₀).Ch) id (·, (1 : G₀)) c t w
  rw [List.map_id] at ez'
  rw [cell, cell, ez', Shuffle.ez_list_map_map, Shuffle.map_eilenbergZilber₂, Shuffle.map_eilenbergZilber₂]
  refine Pl.sh_congr fun q _ => ?_
  simp only [cup, ← List.map_take, ← List.map_drop, List.length_map, List.map_map, Prod.map_fst']
  obtain z | ⟨-, l⟩ := CapAux.faces g q
  · simp only [z, List.map_nil, Sys.of_nil, map_zero]
  generalize q.drop _ = q' at l
  rw [← List.map_map, β₂ _ _ (c.push_mem b.preB (mx _) _), LinearMap.lsmul_apply, ← ((Tgt X T π₀).isCo_of.lin _).smul _ _ (c₀.push_mem pe (mx₀ t) _)]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.smul_apply, mul_comm, mul_smul, eqPush, ← integ_smul (IsPreKer.dist pe _) (Ab.isSch (mx₀ t) x)]
  simp only [← coefficient_brauerQuotient h c hr inv hφ fφ a]
  refine integral_brauerQuotient h c hr om (Ab.isSch (mx _) (adelicGeneralLinearMap i x)) (fun y => ?_) (b.preB.dist _) (IsPreKer.dist pe _) (fun U k => ?_) fun U k e => ?_
  · simpa only [EquivariantOperator.galPt, List.map_map, comp_def, ← adelicGeneralLinearMap_comp, ← vertexEmbeddingMap_comp, fix h] using cg (t.map (vertexEmbeddingMap i)) (adelicGeneralLinearMap i x, y)
  · refine .trans ?_ (low_inv b _ U (by simpa [hg]) k)
    have k (j : SubspaceFlagVertex K N) : generalLinearEmbeddingMap (gal L σ) (vertexEmbeddingMap i j).g = (vertexEmbeddingMap i j).g := congrArg (generalLinearEmbeddingMap · j.g) (fix h)
    refine congrFun (.trans ?_ (b.strict _)) _
    simp only [List.map_map, comp_def, Prod.map, k]
  · have := b.lead (q'.map fun v => (v.1.g, v.2.g)) U (by simpa [hg]) k e
    simp only [List.map_map] at this ⊢; exact this

end ArtinAllFields.SphereSpectrum.BrauerQuotient.O
