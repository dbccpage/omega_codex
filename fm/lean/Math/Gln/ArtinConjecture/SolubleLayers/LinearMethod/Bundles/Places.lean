import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Purity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ClassicalPointExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.LogAdditiveCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TowerIdentities
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Chars Multivectors

variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [IsAlgClosed C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  {D : Setting p} (S : Lev D) (L : D.Layer) (Q : Finset D.Probe)

theorem card_slot : Fintype.card (Slot D.basic.N fun v : D.B.PrimesAboveP L.U => v.K) = L.r := by
  classical
  have ev (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] : Fintype.card (Emb p K) = half K * 2 := by
    rw [← (cmType K true).card_add_card_compl, show (cmType K true)ᶜ = cmType K false by ext; simp [cmType], AnalyticCoordinates.card_cmType, AnalyticCoordinates.card_cmType]
    exact (mul_two _).symm
  obtain ⟨e, -⟩ := D.B.exists_embEquiv L.U
  have e := (Nat.card_congr e).trans (Subgroup.relIndex_mul_index (H := L.U.toSubgroup) (K := D.E.E) (L.le_K.trans D.K_le_E)).symm
  rw [D.E.index_eq, Nat.card_eq_fintype_card, Fintype.card_sigma] at e
  simp only [ev, ← Finset.sum_mul] at e
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, ← Finset.mul_sum]
  exact congrArg₂ (· * ·) D.N_eq (mul_right_cancel₀ two_ne_zero e)

theorem AnticyclotomicPlaces.toT_toCl (g : L.U.toSubgroup) : S.toT L Q (toCl _ _ g) = D.toT S.S ⟨g.1, L.le_K g.2⟩ := by
  rw [← cl_of_mem g.2]
  exact congrArg (D.classGroupToMinusQuotient S.S) ((Cl.map_cl _ _ g.2).trans (cl_of_mem (K := D.K.toSubgroup) (L.le_K g.2)))

theorem Lev.ℓ_toT : ∀ g, S.edge.ℓ (S.toT L Q g) = (Fam.edge D.B L.U (S.plus Q)).ℓ g := (toCl_surjective _ _).forall.2 fun g => by
  rw [AnticyclotomicPlaces.toT_toCl]
  exact (S.hasEll.ellOn_apply ⟨g, L.le_K g.2⟩).trans (Base.HasEll.ellOn_apply (B := D.B) (π := toCl L.U.toSubgroup (S.plus Q)) g).symm

theorem Lev.isHom_toT : (Fam.edge D.B L.U (S.plus Q)).IsHom S.edge (S.toT L Q) := by
  exact ⟨fun _ m => (iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.mpr fun g hg =>
    Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨⟨g.1, L.le_K g.2⟩, hg, (AnticyclotomicPlaces.toT_toCl S L Q g).symm⟩) :
      (Fam.edge D.B L.U (S.plus Q)).D ≤ S.edge.D.comap (S.toT L Q).toMonoidHom) m, fun g _ => by rw [S.ℓ_toT]⟩

theorem Lev.on_units (v : D.B.PrimesAboveP L.U) (u : v.Kˣ) (h : ‖u.1‖ = 1) : S.toT L Q (localToClassGroup D.B L.U _ v u) ∈ S.edge.D ∧
    (S.edge.ℓ (S.toT L Q (localToClassGroup D.B L.U _ v u))).toAdd = D.B.sign v.emb • P.padicLogarithm (Algebra.norm ℚ_[p] u.1) := by
  have m : (D.B.loc L.U v.emb (art _ u)).1 ∈ (D.B.place v.emb).I := D.B.dec_mem_I.2 (hasDeg_artinMap (n := 0) (by rw [h, one_pow, pow_zero]))
  have := ((ClassFieldTheory₃.Model.val_eq (cyclotomicCharacter_artinMap u)).2 0).1 (by rw [ClassFieldTheory₃.norm_norm, h, one_pow, pow_zero])
  rw [S.ℓ_toT, D.B.comp_apply]
  refine ⟨(S.isHom_toT L Q).mem _ (Subgroup.mem_iSup_of_mem _ (Subgroup.mem_iSup_of_mem (D.B.place_mem v.emb) ⟨_, m, rfl⟩)), ?_⟩
  rw [D.B.edge_ℓ, Base.HasEll.ellOn_apply, toAdd_ofAdd, D.B.ell_inertia m, D.B.coe_loc, D.B.eps_dec, cyclotomicCharacter_artinMap, this]; simp

theorem Lev.isLocal (v) : Blk.IsLocal S.edge ((S.toT L Q).comp (localToClassGroup D.B L.U _ v)) := by
  have := LocalCharacterWeights.ultra p v.K
  exact ⟨_, fun u h => S.on_units L Q v u (Pow.norm_of_sub_one h)⟩

theorem AnticyclotomicPlaces.exists_loc (v : D.B.PrimesAboveP L.U) {g} (h : g ∈ (D.B.place v.emb).D) (m : g ∈ L.U) : ∃ s, (D.B.loc L.U v.emb s).1 = g := by
  obtain ⟨s, rfl⟩ := D.B.mem_D.1 h
  exact ⟨⟨s, (D.B.fixingSubgroup_fld _ _).ge m⟩, rfl⟩

theorem Lev.exists_unit (v : D.B.PrimesAboveP L.U) {g : D.GK} (h : g.1 ∈ (D.B.place v.emb).I) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u : v.Kˣ, ‖u.1‖ = 1 ∧ S.toT L Q (localToClassGroup D.B L.U _ v u) = D.toT _ g ^ n := by
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := L.U.toSubgroup)) g.1
  obtain ⟨s, e⟩ := AnticyclotomicPlaces.exists_loc L v (Place.I_le_D _ (pow_mem h n)) m
  obtain ⟨u, u1, u2⟩ := exists_artin_eq (s := s) (n := 0) (D.B.dec_mem_I.1 ((congrArg (· ∈ _) e).mpr (pow_mem h n)))
  refine ⟨n, n0.ne', u, (pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1 (u1.trans (pow_zero _)), ?_⟩
  rw [show localToClassGroup D.B L.U _ v u = toCl _ _ (D.B.loc L.U v.emb s) from onUnits_eq _ u2, ← map_pow, AnticyclotomicPlaces.toT_toCl]
  exact congrArg (D.toT S.S) (Subtype.ext e)

theorem Lev.exists_dir : ∃ μ : D.T S.S →ₜ* Multiplicative ℚ_[p], ∀ v : D.B.PrimesAboveP L.U, ∃ a b : v.Kˣ, ‖a.1‖ = 1 ∧ ‖b.1‖ = 1 ∧
    (S.edge.ℓ (S.toT L Q (localToClassGroup D.B L.U _ v a))).toAdd * (μ (S.toT L Q (localToClassGroup D.B L.U _ v b))).toAdd ≠
      (S.edge.ℓ (S.toT L Q (localToClassGroup D.B L.U _ v b))).toAdd * (μ (S.toT L Q (localToClassGroup D.B L.U _ v a))).toAdd := by
  let d (a b : D.T S.S) (μ : D.T S.S →ₜ* Multiplicative ℚ_[p]) := (S.edge.ℓ a).toAdd * (μ b).toAdd - (S.edge.ℓ b).toAdd * (μ a).toAdd
  have ex (v : D.B.PrimesAboveP L.U) : ∃ a b : D.GK, a.1 ∈ (D.B.place v.emb).I ∧ b.1 ∈ (D.B.place v.emb).I ∧ ∃ μ, d (D.toT _ a) (D.toT _ b) μ ≠ 0 := by
    obtain ⟨g, a, hg, ha⟩ := D.local_rank (D.B.place_mem v.emb) (n := 2) (Nat.le_mul_of_pos_right _ (NeZero.pos p))
    obtain ⟨μ, hμ⟩ : ∃ μ : Fin 2 → D.T S.S →ₜ* Multiplicative ℚ_[p], ∀ i j, (μ i (D.toT _ (g j))).toAdd = 0 ↔ i ≠ j :=
      ⟨fun i => (BaseAux.scale 1).comp ((a i).comp (Tor.map _ D.c S.level.2)), fun i j => (one_mul _).congr_left.trans (PadicInt.coe_eq_zero.trans (ha i j))⟩
    obtain ⟨x, x1, x2, ne⟩ := D.B.exists_ell_ne D.K (D.B.place_mem v.emb)
    by_contra! h
    have e (i j) : (S.edge.ℓ (D.toT _ (g j))).toAdd = 0 ∨ (μ i (D.toT _ ⟨x, x2⟩)).toAdd = 0 ↔ i ≠ j := by
      rw [← mul_eq_zero, ← sub_eq_zero.1 (h ⟨x, x2⟩ (g j) x1 (hg j) (μ i)), mul_eq_zero, hμ, D.B.edge_ℓ, S.hasEll.ellOn_apply]; exact or_iff_right ne
    exact ((e 0 1).2 (by decide)).elim (fun h => (e 1 1).1 (.inl h) rfl) fun h => (e 0 0).1 (.inr h) rfl
  choose a b ha hb ex using ex
  refine (AnticyclotomicPlaces.exists_forall_ne _ (fun v x y n => by simp [d]; ring) ex).imp fun μ h v => ?_
  obtain ⟨m, m0, x, x1, x2⟩ := S.exists_unit L Q v (ha v)
  obtain ⟨n, n0, y, y1, y2⟩ := S.exists_unit L Q v (hb v)
  refine ⟨x, y, x1, y1, fun e => mul_ne_zero (Nat.cast_ne_zero.2 (mul_ne_zero m0 n0)) (h v) ?_⟩
  simp only [x2, y2, map_pow, toAdd_pow, nsmul_eq_mul, d, Nat.cast_mul] at e ⊢
  linear_combination e

theorem Lev.indep (v) : ∃ a b, Indep p (S.toT L Q (localToClassGroup D.B L.U _ v a)) (S.toT L Q (localToClassGroup D.B L.U _ v b)) := by
  obtain ⟨μ, h⟩ := S.exists_dir L Q
  obtain ⟨a, b, -, -, h⟩ := h v
  exact ⟨a, b, _, _, h⟩

theorem AnticyclotomicPlaces.exists_weight {K : PField p} [FiniteDimensional ℚ_[p] K] {G : Type} [CommGroup G] [TopologicalSpace G] (φ : Kˣ →ₜ* G)
    (l μ : G →ₜ* Multiplicative ℚ_[p]) {s : ℤˣ} (hl : ∀ u : Kˣ, ‖u.1‖ = 1 → (l (φ u)).toAdd = s • P.padicLogarithm (Algebra.norm ℚ_[p] u.1))
    (h : ∃ a b : Kˣ, ‖a.1‖ = 1 ∧ ‖b.1‖ = 1 ∧ (l (φ a)).toAdd * (μ (φ b)).toAdd ≠ (l (φ b)).toAdd * (μ (φ a)).toAdd) (σ : Emb p K) :
    ∃ c : G →₀ C, linForm c l ≠ 0 ∧ (∀ q : ℚ_[p], linForm c μ ≠ algebraMap _ C q * linForm c l) ∧ ∀ χ : Chars G C, logForm c χ = wt (χ.comp φ) σ := by
  obtain ⟨c, hc⟩ := exists_der C φ σ
  have lin (μ : G →ₜ* Multiplicative ℚ_[p]) (x : K) (h : ∀ u : Kˣ, ‖u.1‖ = 1 → algebraMap ℚ_[p] _ (μ (φ u)).toAdd = ∑ τ : Emb p K, τ (P.padicLogarithm u.1) * τ x) :
      linForm c μ = algebraMap _ C (σ x) := hc _ (fun τ => algebraMap _ C (τ x)) fun u hu => by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) C, h u hu]; simp only [map_sum, map_mul, Algebra.smul_def]
  have rat (q : ℚ_[p]) {u : Kˣ} (hu : ‖u.1‖ = 1) : ∑ τ : Emb p K, τ (P.padicLogarithm u.1) * τ (algebraMap _ _ q) = algebraMap _ _ (q * P.padicLogarithm (Algebra.norm ℚ_[p] u.1)) := by
    rw [mul_comm q, map_mul, LocalCharacterWeights.padicLog_algebraNorm_eq_sum (p := p) hu, Finset.sum_mul]; simp only [AlgHom.commutes]
  obtain ⟨x, hx⟩ := exists_coef (μ.comp φ)
  have e := lin l (algebraMap ℚ_[p] _ (s : ℤ)) fun u hu => by rw [rat _ hu, hl u hu, Units.smul_def, zsmul_eq_mul]
  rw [σ.commutes] at e
  refine ⟨c, e.trans_ne ((map_ne_zero _).2 ((map_ne_zero _).2 (by simp))), fun q k => ?_, fun χ => hc _ _ fun u hu => by simpa using alog_eq_sum_padicLog_smul_wt p (χ.comp φ) hu⟩
  rw [e, lin μ x hx, IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) C, ← map_mul, ← map_mul, ← σ.commutes] at k
  obtain rfl := σ.toRingHom.injective ((algebraMap _ C).injective k)
  have m (u hu) : (μ (φ u)).toAdd = _ := (algebraMap ℚ_[p] (PadicAlgCl p)).injective ((hx u hu).trans (rat _ hu))
  obtain ⟨a, b, ha, hb, ne⟩ := h
  exact ne (by simp only [m a ha, m b hb, hl a ha, hl b hb, Units.smul_def, zsmul_eq_mul]; ring)

theorem Lev.isWeights (χ₀ : Chars (Cl L.U.toSubgroup (S.plus Q)) C) : ∃ c ≠ (0 : C), ∃ P : Chars (D.T S.S) C → C, IsWeights S.edge P ∧
    ∀ χ, ∏ v, D.basic.P p ((χ₀ * χ.comp (S.toT L Q)).comp (localToClassGroup D.B L.U _ v)) = c * P χ := by
  obtain ⟨μ, h⟩ := S.exists_dir L Q
  choose c c1 c2 c3 using fun v => AnticyclotomicPlaces.exists_weight (C := C) ((S.toT L Q).comp (localToClassGroup D.B L.U _ v)) S.edge.ℓ μ (fun u hu => (S.on_units L Q v u hu).2) (h v)
  refine ⟨1, one_ne_zero, _, ⟨Σ (v : D.B.PrimesAboveP L.U) (_ : Emb p v.K) (_ : Fin D.basic.N), ℤ,
    Finset.univ.sigma fun _ => Finset.univ.sigma fun _ => Finset.univ.sigma fun j => .Ico (D.basic.wt j) D.basic.top, fun i => c i.1 i.2.1,
    fun i => wt (χ₀.comp (localToClassGroup D.B L.U _ i.1)) i.2.1 + i.2.2.2, μ, fun _ _ => c1 _ _, fun _ _ => c2 _ _, fun _ => rfl⟩, fun χ => ?_⟩
  simp only [one_mul, Finset.prod_sigma, Basic.P, Basic.poly]
  refine Fintype.prod_congr _ _ fun v => Fintype.prod_congr _ _ fun σ => Fintype.prod_congr _ _ fun j => Finset.prod_congr rfl fun i _ => ?_
  rw [add_left_comm, ← add_assoc, c3, ← wt_mul]; rfl

theorem AnticyclotomicPlaces.exists_lev {A : Set (Place p)} (fin : (Place.char '' A).Finite) (h : ∀ w ∈ A, D.Good w ∧ w.IsDeep D.K) : ∃ S : Lev D, D.pR ∪ A ⊆ S.S := by
  have f : R.Moduli.Fresh D.toR ∅ (primesOf D.K A) := ⟨isPrimeSet_primesOf _ fin, by
    rintro _ ⟨w, m, g, hg, rfl⟩; exact ⟨(D.good_smul (D.K_le_F hg)).2 (h w m).1, (h w m).2.smul hg, fun _ => id⟩⟩
  obtain ⟨T, le, g, c⟩ := (f.isGoodModulus D.isGoodModulus_basePlaces).exists_cStable
  exact ⟨⟨T, g.toIsLevel, c, fun w a b => ⟨g.good w a b, g.deep w a b⟩⟩, fun w m => le (m.imp_right fun m => ⟨w, m, w.mem_prime_self _⟩)⟩

theorem Lev.eventually_onto : ∀ᶠ T : Lev D in atTop, ∀ (ι : Type) (v : ι → Place p), (∀ i, v i ∈ S.plus Q) → (∀ i j, ∀ g ∈ L.U, g • v i = v j → i = j) →
    ∀ f : ∀ i, ↥((v i).D ⊓ L.U) →ₜ* Multiplicative ℤ_[p], ∃ F : Cl L.U.toSubgroup (T.plus Q) →ₜ* Multiplicative ℤ_[p],
      (∀ i (x : ↥((v i).D ⊓ L.U)), F (cl _ _ x.1) = f i x) ∧ ((∀ i, v i ∉ pPlaces p) → ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L.U → F (cl _ _ g) = 1) := by
  have lev : IsLevel L.U.toSubgroup (S.plus Q) := Fact.out
  obtain ⟨A, aux, deep, onto⟩ := Aux.exists_onto D.p_ne_two (D.K_complex.mono L.le_K) lev
    (Aux.Generates.compl (M := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _)) fun h => by
      obtain ⟨g, m, -, e, gd⟩ := D.exists_goodElt (one_mem _) L.U
      obtain ⟨x, hx, rfl⟩ := h ⟨m, e⟩
      rw [one_mul] at gd; exact gd.2 hx)
  obtain ⟨T₀, sub⟩ := AnticyclotomicPlaces.exists_lev (D := D) (A := {w ∈ A | D.Good w ∧ w.IsDeep D.K}) (aux.primeSet.finite.subset (Set.image_mono (Set.sep_subset ..))) fun _ => And.right
  replace sub : A ⊆ T₀.S := fun w m => by
    obtain ⟨q, q1, ⟨g, hg, rfl⟩, q3, q4, -, op⟩ := aux.frob w m
    have n := op ((isClosed_singleton.preimage D.toΓ.continuous).isCompact.image continuous_subtype_val).isClosed.isOpen_compl
    exact T₀.level.stable g (L.le_K hg) _ (sub (.inr ⟨q1, ⟨q3.moving.not_mem_pPlaces, _, q3.isFrob.mem_D, L.le_K q3.isFrob.1, fun e => n ⟨_, e, rfl⟩⟩,
      q3.moving, fun x hx => (deep _ q1).2 ⟨hx.1, q4 hx.1⟩⟩))
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop T₀] with T (a : S.S ⊆ T.S) (b : T₀.S ⊆ T.S) ι v mem inj f
  obtain ⟨F, f1, f2, f3⟩ := onto.exists_char v mem inj f
  obtain ⟨E, hE⟩ := Aux.exists_cl (S := T.plus Q) F fun w n => f3 w (fun m => n (.inl (b (sub m)))) fun i m =>
    n (System.prime_subset (Fact.out : IsLevel L.U.toSubgroup (T.plus Q)).stable ((mem i).imp_left (a ·)) m)
  exact ⟨E, fun i x => (hE _ x.2.2).trans (f1 i _ x.2.1), fun n w hw g m l => (hE g l).trans (f2 w (lev.2 hw)
    (fun i => (System.disjoint_prime (isLevel_pPlaces _).stable (n i)).notMem_of_mem_left hw) _ m)⟩

theorem Lev.eventually_tame {ι : Type} (q : ι → Marked p) (deep : ∀ i, (q i).IsDeep L.U) (mem : ∀ i, (q i).w ∈ S.plus Q)
    (inj : ∀ i j, ∀ g ∈ L.U, g • (q i).w = (q j).w → i = j) : ∀ᶠ T : Lev D in atTop, ∀ a b : ι → ℤ_[p],
    ∃ F : Cl L.U.toSubgroup (T.plus Q) →ₜ* Multiplicative ℤ_[p], (∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L.U → F (cl _ _ g) = 1) ∧
      (∀ i, F (cl _ _ (q i).τ) = .ofAdd (a i)) ∧ ∀ i, F (cl _ _ (q i).φ) = .ofAdd (b i) := by
  filter_upwards [S.eventually_onto L Q] with T h a b
  choose c c1 c2 _ using fun i => (deep i).exists_coords
  have lin (a b : ℤ_[p]) : ∃ f : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p], ∀ z, f (.ofAdd z) = .ofAdd (a * z.1 + b * z.2) :=
    ⟨Aux.mulHom (.coprod (.mulLeft a) (.mulLeft b)) (by fun_prop : Continuous fun z : _ × _ => a * z.1 + b * z.2), fun _ => rfl⟩
  choose l hl using lin
  obtain ⟨F, f1, f2⟩ := h ι _ mem inj fun i => (l (a i) (b i)).comp (c i)
  refine ⟨F, f2 fun i => (deep i).moving.not_mem_pPlaces, fun i => ?_, fun i => ?_⟩
  · rw [f1 i ⟨_, Place.I_le_D _ (deep i).isTau.1.1, (deep i).isTau.1.2⟩, ContinuousMonoidHom.comp_toFun, c1 i _ rfl, hl]; simp
  · rw [f1 i ⟨_, (deep i).isFrob.mem_D, (deep i).isFrob.1⟩, ContinuousMonoidHom.comp_toFun, c2 i _ rfl, hl]; simp

theorem eventually_full : ∀ᶠ T : Lev D in atTop, Blk.Full (localToClassGroup D.B L.U (T.plus Q)) := by
  filter_upwards [Lev.eventually_onto ⊥ L Q] with T h
  refine AnticyclotomicPlaces.full _ fun f => ?_
  let π (v : D.B.PrimesAboveP L.U) : v.K.fixingSubgroup →ₜ* ↥((D.B.place v.emb).D ⊓ L.U) :=
    ⟨.mk' (fun s => ⟨D.B.dec v.emb s, D.B.mem_D.2 ⟨_, rfl⟩, (D.B.loc L.U v.emb s).2⟩) fun a b => Subtype.ext (map_mul (D.B.dec v.emb) a.1 b.1),
      ((D.B.dec _).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have (v : D.B.PrimesAboveP L.U) : CompactSpace v.K.fixingSubgroup := isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed _).isCompact
  choose l hl using fun v => BaseAux.descend (π v) (fun x => (AnticyclotomicPlaces.exists_loc L v x.2.1 x.2.2).imp fun _ e => Subtype.ext e) (f v) fun s e => by
    rw [show s = 1 from Subtype.ext (D.B.dec_injective v.emb ((congrArg Subtype.val e).trans (map_one (D.B.dec v.emb)).symm)), map_one]
  obtain ⟨F, e, -⟩ := h _ _ (fun v : D.B.PrimesAboveP L.U => .inl (D.B.place_mem v.emb)) (D.B.isReps L.U).3 l
  exact ⟨F, fun v s => (congrArg F (cl_of_mem (π v s).2.2)).symm.trans ((e v _).trans (hl v s))⟩

variable {L Q}

theorem AnticyclotomicPlaces.eventually_exists_prescribed_values (h : L.Splits Q) : ∀ᶠ T : Lev D in atTop, ∀ a b : L.Places Q → ℤ_[p],
    ∃ F : Cl L.U.toSubgroup (T.plus Q) →ₜ* Multiplicative ℤ_[p], (∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L.U → F (cl _ _ g) = 1) ∧
      (∀ z : L.Places Q, F (cl _ _ (L.marked z.1.1 z.2).τ) = .ofAdd (a z)) ∧ ∀ z : L.Places Q, F (cl _ _ (L.marked z.1.1 z.2).φ) = .ofAdd (b z) := by
  refine Lev.eventually_tame ⊥ L Q (fun z : L.Places Q => L.marked z.1.1 z.2) (fun z => R.Setting.Layer.marked_isDeep (L := L) (h.split _ z.1.2) z.2)
    (fun z => .inr (Set.mem_iUnion.2 ⟨z.1, _, (L.lift z.2).2, rfl⟩)) fun ⟨q, a⟩ ⟨q', b⟩ g hg e => ?_
  let x : D.GK := (L.lift b)⁻¹ * (⟨g, L.le_K hg⟩ * L.lift a)
  have hx : x.1 • q.1.w = q'.1.w := by simp only [x, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]; exact e
  obtain rfl : q = q' := Subtype.ext (h.distinct _ q.2 _ q'.2 ⟨_, x.2, hx⟩)
  have one (y : D.GK) (m : y.1 ∈ L.U) : L.toGal y = 1 := (QuotientGroup.eq_one_iff y).2 m
  symm; simpa only [x, map_mul, map_inv, one ⟨g, L.le_K hg⟩ hg, one_mul, L.toGal_lift, inv_mul_eq_one, Prod.mk.injEq, true_and] using one x (h.split _ q.2 ⟨hx, x.2⟩)

section
variable {S} {l : Cl L.U.toSubgroup (S.plus Q) →ₜ* Multiplicative ℤ_[p]}

theorem AnticyclotomicPlaces.on_edge (h : ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L.U → l (cl _ _ g) = 1) : (Fam.edge D.B L.U (S.plus Q)).D ≤ l.toMonoidHom.ker :=
  iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun g hg => (congrArg l (cl_of_mem g.2)).symm.trans (h w hw g (w.I_le_D hg) g.2)

theorem AnticyclotomicPlaces.map_locs_eq_one_of_decomposition (h : ∀ w ∈ pPlaces p, ∀ g ∈ w.D, g ∈ L.U → l (cl _ _ g) = 1) (v u) : l (localToClassGroup D.B L.U _ v u) = 1 := by
  have m := (D.B.loc L.U v.emb (art _ u)).2
  rw [D.B.comp_apply]
  exact (congrArg l (cl_of_mem m)).symm.trans (h _ (D.B.place_mem v.emb) _ (D.B.mem_D.2 ⟨_, rfl⟩) m)

protected theorem Lev.Arcs.edge {y} (h : S.Arcs L Q y) (J) : ∀ d ∈ (Fam.edge D.B L.U (S.plus Q)).D, y J d = 1 := AnticyclotomicPlaces.on_edge (h.tame J)
protected theorem Lev.Arcs.locs {y} (h : S.Arcs L Q y) (J v u) : y J (localToClassGroup D.B L.U _ v u) = 1 := AnticyclotomicPlaces.map_locs_eq_one_of_decomposition (h.tame J) v u
end

theorem eventually_tame (h : L.Splits Q) : ∀ᶠ S : Lev D in atTop,
    letI e := Sum.elim (fun z : L.Places Q => cl L.U.toSubgroup (S.plus Q) (L.marked z.1.1 z.2).τ) fun z : L.Places Q => cl _ _ (L.marked z.1.1 z.2).φ
    ∀ k, ∃ a : Cl L.U.toSubgroup (S.plus Q) →ₜ* Multiplicative ℤ_[p],
      a (e k) = .ofAdd 1 ∧ (∀ j ≠ k, a (e j) = 1) ∧ ∀ d ∈ (Fam.edge D.B L.U (S.plus Q)).D, a d = 1 := by
  classical
  filter_upwards [AnticyclotomicPlaces.eventually_exists_prescribed_values h] with S h k
  obtain ⟨a, a1, a2, a3⟩ := h (fun z => if .inl z = k then 1 else 0) fun z => if .inr z = k then 1 else 0
  exact ⟨a, by cases k <;> simp [a2, a3], fun j n => by cases j <;> simp [a2, a3, n], AnticyclotomicPlaces.on_edge a1⟩

theorem eventually_arcs (h : L.Splits Q) : ∀ᶠ S : Lev D in atTop, D.R ⊆ S.S ∧
    Wide D.B D.pR (Fam.Ch.res (Fam.br D false) L.le_K) (S.plus Q) ∧ ∃ y, S.Arcs L Q y := by
  obtain ⟨A, f, w, m⟩ := R.Moduli.exists_fresh_nonempty D.toR (Z := ∅) (by simp)
  obtain ⟨S, sub⟩ := AnticyclotomicPlaces.exists_lev f.1.finite fun w m => (f.2 w m).imp_right And.left
  have d := (f.2 w m).2.1.mono (L := L.U.toSubgroup) L.le_K
  obtain ⟨τ, hτ⟩ : ∃ τ, w.IsTau L.U τ := Cheb.exists_isTau L.U w
  filter_upwards [eventually_ge_atTop S, eventually_full L Q,
    S.eventually_tame L Q (fun _ : Unit => ⟨w, τ, D.someFrob L.U L.le_K w⟩) (fun _ => ⟨⟨d.1, hτ, D.isFrob_someFrob L.U L.le_K w⟩, d⟩) (fun _ => .inl (sub (.inr m))) (by simp),
    AnticyclotomicPlaces.eventually_exists_prescribed_values h] with T (le : S.S ⊆ T.S) full tame arcs
  obtain ⟨l, l1, l2, -⟩ := tame 1 1
  choose y y1 y2 y3 using arcs
  refine ⟨fun _ m => le (sub (.inl (.inr m))), ⟨fun _ m => .inl (le (sub (.inl m))), fun _ _ _ _ => rfl, full, l, ?_, AnticyclotomicPlaces.map_locs_eq_one_of_decomposition l1⟩,
    fun J => y (fun z => if z ∈ J then 1 else 0) fun z => if z ∈ J then 0 else -1, fun _ => y1 _ _, fun _ => y2 _ _, fun _ => y3 _ _⟩
  · rintro rfl; exact zero_ne_one (α := ℤ_[p]) (l2 ())

variable (L) in
theorem AnticyclotomicPlaces.pReached : Fam.PReached D L.U :=
  Z.step_induction (P := Fam.PReached D) (K := D.Kω) (R.Setting.Layer.isGalPExt (le_top : L ≤ ⊤))
    (.single ⟨⟨⟨D.Kω_le_K, fun _ hg _ => D.conj_mem_Kω (D.K_le_F hg)⟩, Z.relIndex_Kω D.toR ▸ Nat.prime_two⟩, .inr (inf_of_le_right D.Kω_le_K).symm⟩)
    fun _ _ _ g e r => r.tail ⟨⟨g, by rw [e]; exact Fact.out⟩, .inl e⟩

end ArtinSoluble.L.LagrangianBundles
