import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.LocalComponents.PadicClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.LocalComponents.ToralComponent
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Multivectors.LocalComponents
open Loc
open Op hiding Level
open Op.Cl (Cu)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {N : ℕ} (X : Frame 𝔰.Q K 𝒦)
  {𝒱 : Weight N} {π : Z.Form} {v : P}

theorem atP_eq (k : GL (Fin N) (𝒦 v)) : atP X v k = finitePlaceInclusion₂ (X.pl v) (k.map (X.iso v).symm.toRingHom) := rfl

theorem map_symm {F E : Type} [CommRing F] [CommRing E] (e : F ≃+* E) (k : GL (Fin N) E) : (k.map e.symm.toRingHom).map e.toRingHom = k :=
  Units.ext (Matrix.ext fun _ _ => e.apply_symm_apply _)

theorem atP_map_iso (k : GL (Fin N) _) : atP X v (k.map (X.iso v).toRingHom) = finitePlaceInclusion₂ (X.pl v) k := congrArg (finitePlaceInclusion₂ _) (map_symm (X.iso v).symm k)

theorem map_π (v) (a : FiniteAdelicGeneralLinear₂ K N) : a.map (X.π v) = (cpt (X.pl v) a).map (X.iso v).toRingHom := Units.ext (Matrix.ext fun _ _ => X.π_eq _ _)

theorem mem_KO_of_map_mem_J (Λ : Line (𝒦 v) N) {k : GL (Fin N) _} (h : k.map (X.iso v).toRingHom ∈ Λ.J) : k ∈ RamanujanSelberg.KO (X.pl v) N := by
  have int (k : GL (Fin N) _) (h : k.map (X.iso v).toRingHom ∈ Λ.J) : ∃ A, ((X.pl v).adicCompletionIntegers K).subtype.mapMatrix A = k.1 := by
    refine ⟨.of fun i j => ⟨k i j, show Valued.v (k i j) ≤ 1 from Valued.toNormedField.norm_le_one_iff.1 (not_lt.1 fun l => ?_)⟩, rfl⟩
    have t := ((X.homeo v).continuous.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_inv (k i j)).trans_lt (inv_lt_one_of_one_lt₀ l)))
    simp only [Function.comp_def, map_pow, map_zero, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, map_inv₀, norm_inv] at t
    exact (Λ.int _ h i j).not_gt ((inv_lt_one₀ (norm_pos_iff.2 ((map_ne_zero (X.iso v)).2 (norm_pos_iff.1 (one_pos.trans l))))).1 t)
  obtain ⟨A, a⟩ := int k h
  obtain ⟨D, d⟩ := int k⁻¹ (Λ.J.inv_mem h)
  have inj : Function.Injective (((X.pl v).adicCompletionIntegers K).subtype.mapMatrix (m := Fin N)) := map_injective Subtype.val_injective
  exact ⟨⟨A, D, inj (by rw [map_mul, a, d, k.mul_inv, RingHom.map_one]), inj (by rw [map_mul, a, d, k.inv_mul, RingHom.map_one])⟩, Units.ext a⟩

theorem isMult {H Y : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H} (irr : ρ.IsIrreducible)
    (sm : ∀ x, IsOpen {a | ρ a x = x}) {σ : Representation ℂ (GL (Fin N) ((X.pl v).adicCompletion K)) Y} (iσ : σ.IsIrreducible)
    {T : Y →ₗ[ℂ] H} (T0 : T ≠ 0) (r : ℝ) (hT : ∀ g y, ρ (finitePlaceInclusion₂ _ g) (T y) = nu r g.det • T (σ g y)) {ι : ℂ →+* ℂ_[p]} {η : Fin N → (𝒦 v)ˣ →* ℂ_[p]ˣ}
    (rat : ∀ i u, (η i u : ℂ_[p]) ∈ ι.fieldRange) (ev : Y →ₗ[ℂ] ℂ)
    (h : ∀ f : _ → ℂ, InPrincipalSeries η (fun g => ι (f g)) → ∃ y, ∀ b : GL (Fin N) _, nu r b.det * ev (σ b y) = f (b.map (X.iso v).toRingHom)) :
    IsMult ι (ρ.comp (atP X v)) η := by
  have stable {G : Type} [Group G] (ρ : Representation ℂ G H) (y a) : ∀ x ∈ orb ρ y, ρ a x ∈ orb ρ y :=
    orb_le (.comap (ρ a) _) fun b => by simpa using mem_orb ρ (a * b) y
  refine ⟨rat, fun x => (locConst_orbit ρ ((sm x).mem_nhds (by simp))).comp_continuous (continuous_atP v), fun y y0 S h x => ?_, fun f hf => ?_⟩
  · refine orb_le S (fun a => ?_) (Op.Cl.mem_of_irr irr _ (stable ρ y) (by simpa using mem_orb ρ 1 y) y0 x)
    have := h (ρ (a * (finitePlaceInclusion₂ _ (cpt (X.pl v) a))⁻¹)) (fun g x => Op.Cl.apply_comm ρ (Op.Cl.commute_localEmbedding₃ (w := X.pl v) (by simp) _).symm x)
      ((cpt (X.pl v) a).map (X.iso v).toRingHom)
    rwa [MonoidHom.comp_apply, atP_map_iso, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at this
  have all (S : Submodule ℂ H) (st : ∀ g, ∀ x ∈ S, ρ (finitePlaceInclusion₂ (X.pl v) g) x ∈ S) {x} (m : T x ∈ S) (x0 : x ≠ 0) (y) : T y ∈ S := by
    obtain e | e := iσ.eq_bot_or_eq_top ⟨S.comap T, fun g y m => (S.smul_mem_iff (nu_ne r g.det)).1 (hT g y ▸ st g _ m)⟩
    exacts [(x0 (e.le m)).elim, e.ge (x := y) trivial]
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by_contra fun n =>
    T0 (LinearMap.ext (all ⊥ (by simp) e n)))
  obtain ⟨y, hy⟩ := h f hf
  refine ⟨T y, ev ∘ₗ R, fun g => ?_, fun z m z0 => ?_⟩
  · rw [MonoidHom.comp_apply, atP_eq, hT, map_smul, LinearMap.comp_apply, ← R.comp_apply T, hR]
    exact (hy _).trans (congrArg f (map_symm _ g))
  obtain ⟨z, rfl⟩ := orb_le T.range (fun g => ⟨_, (T.map_smul _ _).trans (hT _ y).symm⟩) m
  exact all _ (fun g => atP_map_iso X g ▸ stable (ρ.comp (atP X v)) (T z) _) (by simpa using mem_orb (ρ.comp (atP X v)) 1 (T z)) (ne_zero_of_map z0) y

variable {X} {Λ : ∀ v, Line (𝒦 v) N} {η : ∀ v, Fin N → (𝒦 v)ˣ →* ℂ_[p]ˣ} {ω : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]}

theorem exists_cuspClassData_isMult {W : Basic} (hπ : Fam.IsBasic B W π) {g} (hX : X.Along g) (wt : ArtinGalois.Z.HasWeights₂ π K fun _ => 𝒱.wt)
    (par : ∀ v, IsPar B π (g v) (η v)) {e : ℕ} (toral : ∀ v, Fam.ToralAt π v e) :
    ∃ C : Cu (complexTwistedRep X.emb 𝒱 0) π, ∀ v, IsMult 𝔰.Q.ι (C.ρ.comp (atP X v)) (η v) := by
  have := X.totallyComplex
  obtain rfl : π.K = K := (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans
    ((congrArg IntermediateField.fixedField wt.1).trans (InfiniteGalois.fixedField_fixingSubgroup _))
  obtain rfl : π.f.n = N := wt.2.1
  obtain ⟨c⟩ := cuspClasses π _ X.emb 𝒱 0 (by simpa)
  have M v : IsMult 𝔰.Q.ι (c.ρ.comp (atP X v)) (η v) := by
    obtain ⟨σ, l⟩ := π.exists_locOf (X.pl v)
    obtain ⟨rat, ev, h⟩ := exists_series hπ (X.homeo v).continuous (fun x => by rw [← hX, X.π_eq]; rfl) (par v) toral l
    obtain ⟨T, T0, hT⟩ := c.loc _ σ l
    rw [𝔰.ι_eq]
    exact isMult X c.irr c.smooth σ.irr T0 (π.x + (π.f.n - 1) / 2) hT rat ev h
  refine ⟨⟨c.H, c.ρ, c.irr, c.smooth, c.adm, c.cl, ?_, ?_, ?_, (C.Zeta.place_surjective_of_field π.K).forall.2 fun v => ⟨v, rfl, c.unr v⟩, ?_⟩, M⟩ <;> rw [Op.Cl.eulerAt_self]
  exacts [c.image, c.ker, c.smul, fun w x h ϖ u j l => (eq_or_ne x 0).elim (by simp +contextual) fun n =>
    (finsum_mem_eq_finite_toFinset_sum _ _).symm.trans ((c.sph w x n h).2 ϖ u j l)]

variable (C : Cu (complexTwistedRep X.emb 𝒱 0) π) {S : Set (RamanujanSelberg.Pl K)}

def IsNew (S : Set (RamanujanSelberg.Pl K)) (Λ : ∀ v, Line (𝒦 v) N) (T : Finset P) (x : C.H) : Prop := (∀ w ∈ tame p K \ S, ∀ g ∈ RamanujanSelberg.KO w N, C.ρ (finitePlaceInclusion₂ w g) x = x) ∧
  ∀ v ∈ T, ∀ (k : (Λ v).J) c, 𝔰.Q.ι c = (Λ v).ϰ k → C.ρ (atP X v k) x = c • x

theorem exists_new (M : ∀ v, IsMult 𝔰.Q.ι (C.ρ.comp (atP X v)) (η v)) (sph : ∀ v, (Λ v).IsSph (η v) (ω v)) (unr : ∀ v ∉ above p S, π.Unr v) (T) :
    ∃ x ≠ 0, IsNew C S Λ T x := by
  induction T using Finset.induction with
  | empty =>
    refine (Op.Cl.exists_sph C.irr C.smooth).imp fun x h => ⟨h.1, fun w t => ?_, by simp⟩
    obtain ⟨v, u, e⟩ := C.unr w
    exact h.2 w (e.1 (unr v (·.elim ((mem_tame u).1 t.1) fun ⟨w', s, u'⟩ => t.2 (HeightOneSpectrum.ext (u'.trans u.symm) ▸ s))))
  | insert v T n ih =>
    obtain ⟨x, x0, a, b⟩ := ih
    obtain ⟨z, m, z0, e⟩ := (M v).exists_eigen (sph v) x0
    have keep {w} (ne : X.pl v ≠ w) (g) (c : ℂ) (h : C.ρ (finitePlaceInclusion₂ w g) x = c • x) : C.ρ (finitePlaceInclusion₂ w g) z = c • z :=
      Module.End.mem_eigenspace_iff.1 <| orb_le _ (fun k => Module.End.mem_eigenspace_iff.2 (by
        rw [MonoidHom.comp_apply, atP_eq, Op.Cl.apply_comm C.ρ (Op.Cl.commute_localEmbedding₃ (AdelicRules.cpt_jF_of_ne ne g) _), h, map_smul])) m
    exact ⟨z, z0, fun w t g k => by simpa using keep (Op.Cl.pl_ne_of_mem_tame X t.1 v) g 1 (by simp [a w t g k]),
      (Finset.forall_mem_insert _ _ _).2 ⟨e, fun u t k c h => keep (X.pl.injective.ne (ne_of_mem_of_not_mem t n).symm) _ c (b u t k c h)⟩⟩

variable (X Λ) in
theorem exists_product_nebentypus : ∃ (G : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (ϰ : G →* ℂ_[p]ˣ), IsOpen (G : Set (FiniteAdelicGeneralLinear₂ K N)) ∧ IsLocallyConstant ϰ ∧ (∀ a ∈ G, ∀ v, a.map (X.π v) ∈ (Λ v).J) ∧
    (∀ a, (∀ v, cpt (X.pl v) a = 1) → ∃ h, ϰ ⟨a, h⟩ = 1) ∧ ∀ v (k : (Λ v).J), ∃ h, ϰ ⟨atP X v k, h⟩ = (Λ v).ϰ k := by
  obtain ⟨G, m⟩ : ∃ G : Subgroup (FiniteAdelicGeneralLinear₂ K N), ∀ a, a ∈ G ↔ ∀ v, a.map (X.π v) ∈ (Λ v).J :=
    ⟨⨅ v, (Λ v).J.comap (GeneralLinearGroup.map (X.π v)), fun _ => Subgroup.mem_iInf⟩
  have c v : Continuous (GeneralLinearGroup.map (n := Fin N) (X.π v)) := Continuous.units_map _ (continuous_id.matrix_map (X.cont v))
  let f v : G →* (Λ v).J := ((GeneralLinearGroup.map (X.π v)).comp G.subtype).codRestrict _ fun a => (m a).1 a.2 v
  obtain ⟨ϰ, e⟩ : ∃ ϰ : G →* ℂ_[p]ˣ, ∀ a, ϰ a = ∏ v, (Λ v).ϰ (f v a) := ⟨∏ v, (Λ v).ϰ.comp (f v), by simp⟩
  have key (a : FiniteAdelicGeneralLinear₂ K N) (k : ∀ v, (Λ v).J) (h : ∀ v, a.map (X.π v) = k v) : ∃ h, ϰ ⟨a, h⟩ = ∏ v, (Λ v).ϰ (k v) :=
    ⟨(m a).2 fun v => h v ▸ (k v).2, (e _).trans (Fintype.prod_congr _ _ fun v => congrArg _ (Subtype.ext (h v)))⟩
  refine ⟨G, ϰ, ?_, (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, fun a => (m a).1, fun a h => ?_, fun v k => ?_⟩
  · convert isOpen_iInter_of_finite fun v => (Λ v).isOpen.preimage (c v); ext; simp [m]
  · filter_upwards [eventually_all.2 fun v => ((Λ v).smooth.comp_continuous (f := f v) (((c v).comp continuous_subtype_val).subtype_mk _)).eventually_eq a] with b h
    rw [e, e]; exact Fintype.prod_congr _ _ h
  · simpa using key a 1 (by simp [map_π, h])
  · refine (key _ (Pi.mulSingle v k) fun u => ?_).imp fun _ e => e.trans ((Fintype.prod_eq_single v fun u n => by simp [n]).trans (by simp))
    rw [map_π, atP_eq]
    obtain rfl | n := eq_or_ne u v
    exacts [by rw [AdelicRules.component_localEmbedding₃, map_symm, Pi.mulSingle_eq_same], by simp [AdelicRules.cpt_jF_of_ne (X.pl.injective.ne n), n]]

theorem exists_neat_subgroup_maximal_away {W : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (o : IsOpen (W : Set (FiniteAdelicGeneralLinear₂ K N))) (q : RamanujanSelberg.Pl K) : ∃ U ≤ W, IsNeat U ∧ (∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N) ∧
    (∀ T : Set (RamanujanSelberg.Pl K), ∀ u ∈ U, part T u ∈ U) ∧ ∀ (T : Set (RamanujanSelberg.Pl K)) a, q ∉ T → (∀ w ∈ T, cpt w a ∈ RamanujanSelberg.KO w N ∧ finitePlaceInclusion₂ w (cpt w a) ∈ W) → part T a ∈ U := by
  have : CharZero (q.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨I, oI, free⟩ := Op.Cl.exists_torsionFree (q.adicCompletion K) N
  let J (w : RamanujanSelberg.Pl K) := RamanujanSelberg.KO w N ⊓ (W ⊓ I.comap (cpt q)).comap (Op.Cl.jH w)
  obtain ⟨U, m⟩ : ∃ U : Subgroup (FiniteAdelicGeneralLinear₂ K N), ∀ u, u ∈ U ↔ ∀ w, cpt w u ∈ J w := ⟨⨅ w, (J w).comap (cpt w), fun _ => Subgroup.mem_iInf⟩
  have full {w} (n : w ≠ q) {g} (h : g ∈ RamanujanSelberg.KO w N ∧ finitePlaceInclusion₂ w g ∈ W) : g ∈ J w := ⟨h.1, h.2, show cpt q (finitePlaceInclusion₂ w g) ∈ I by simp [AdelicRules.cpt_jF_of_ne n.symm]⟩
  have M {T : Set (RamanujanSelberg.Pl K)} {a} (h : ∀ w ∈ T, cpt w a ∈ J w) : part T a ∈ U := (m _).2 fun w => by
    rw [AdelicRules.cpt_part]; split_ifs with k; exacts [h w k, one_mem _]
  have ae : ∀ᶠ w in cofinite, J w = RamanujanSelberg.KO w N := ((Op.Cl.eventually_jF_mem (o.mem_nhds W.one_mem)).and (eventually_cofinite_ne q)).mono fun w h =>
    le_antisymm inf_le_left fun g k => full h.2 ⟨k, h.1 g k⟩
  refine ⟨U, fun u h => Op.Cl.mem_of_parts (K := K) (W.isClosed_of_isOpen o) fun w => AdelicRules.localEmbedding_cpt_eq_part u ▸ ((m u).1 h w).2.1, ?_, fun u h w => ((m u).1 h w).1,
    fun T u h => M fun w _ => (m u).1 h w, fun T a n h => M fun w t => full (ne_of_mem_of_not_mem t n) (h w t)⟩
  exact isNeat_of_isLevel (R := ℤ) (ϰ := 1) (eventually_cofinite.1 ae)
    ⟨J, ⊤, fun w => ⟨Op.Cl.isOpen_maximalCompact₆.inter ((o.inter (oI.preimage (Op.Cl.continuous_cpt q))).preimage (AdelicRules.continuous_localEmbedding₅ w)), inf_le_left, isOpen_univ⟩,
      fun _ => not_not.1, ⟨q, fun g h => free g (AdelicRules.component_localEmbedding₃ g ▸ h.2.2)⟩, m, fun _ _ => rfl⟩

theorem exists_fits (fin : S.Finite) (ne : (S ∩ tame p K).Nonempty) {x} (h : IsNew C S Λ .univ x) :
    ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (ϰ : U →* ℂ_[p]ˣ), Fits X 𝒱 hU ϰ S Λ ∧ ∀ u : U, ∃ c, 𝔰.Q.ι c = ϰ u ∧ C.ρ u x = c • x := by
  obtain ⟨q, qS, qt⟩ := ne
  obtain ⟨G, ϰ, oG, sm, inJ, one, neb⟩ := exists_product_nebentypus X Λ
  obtain ⟨W, m⟩ : ∃ W : Subgroup G, ∀ u : G, u ∈ W ↔ ∃ c, 𝔰.Q.ι c = ϰ u ∧ C.ρ u x = c • x :=
    ⟨⟨⟨⟨{u | ∃ c, 𝔰.Q.ι c = ϰ u ∧ C.ρ u x = c • x}, fun ⟨c, a, b⟩ ⟨d, a', b'⟩ => ⟨c * d, by simp [a, a'], by simp [b, b', smul_smul, mul_comm]⟩⟩, 1, by simp⟩,
      fun {u} ⟨c, a, b⟩ => ⟨c⁻¹, by simp [a], by
        rw [eq_inv_smul_iff₀ (ne_zero_of_map (a.trans_ne (Units.ne_zero _))), ← map_smul, ← b]; exact C.ρ.inv_self_apply u.1 x⟩⟩, fun _ => .rfl⟩
  obtain ⟨U, le, hU, int, prod, big⟩ := exists_neat_subgroup_maximal_away (W := W.map G.subtype) (oG.isOpenMap_subtype_val _ (Subgroup.isOpen_mono
    (H₁ := ϰ.ker ⊓ (Op.Cl.stab C.ρ x).subgroupOf G) (fun u k => (m u).2 ⟨1, by simp [show ϰ u = 1 from k.1], k.2.trans (one_smul ℂ x).symm⟩)
      ((sm {1}).inter ((C.smooth x).preimage continuous_subtype_val)))) q
  have l := le.trans (Subgroup.map_subtype_le W)
  refine ⟨U, hU, ϰ.comp (Subgroup.inclusion l), ?_, fun u => (m ⟨u, l u.2⟩).1 ((Subgroup.mem_map_iff_mem G.subtype_injective).1 (le u.2))⟩
  have mem (a : FiniteAdelicGeneralLinear₂ K N) (k : ∀ v, a.map (X.π v) ∈ (Λ v).J) : part (tame p K)ᶜ a ∈ U := big _ a (· qt) fun w t => by
    obtain ⟨v, rfl⟩ := X.range_place.ge t
    refine ⟨mem_KO_of_map_mem_J X (Λ v) (map_π X v a ▸ k v), ?_⟩
    rw [← atP_map_iso, ← map_π]
    obtain ⟨i, e⟩ := neb v ⟨_, k v⟩
    exact ⟨⟨_, i⟩, (m _).2 ((nebentypus_mem_range (Λ v) 𝔰.Q.ι ⟨_, k v⟩).imp fun c hc => ⟨e ▸ hc, h.2 v (by simp) _ c hc⟩), rfl⟩
  have nt := Op.Cl.pl_notMem_tame X
  refine ⟨fin, ⟨int, prod, fun a k => ⟨⟨_, big (tame p K \ S) a (·.2 qS) fun w t => ⟨k w, ?_⟩⟩, rfl, (one (part (tame p K \ S) a) (by simp [nt])).2⟩,
    sm.comp_continuous (continuous_inclusion l), fun u e => ?_⟩, fun a => ⟨fun k v => ?_, mem a⟩, fun v k => ⟨⟨_, ?_⟩, rfl, (neb v k).2⟩⟩
  · obtain ⟨i, e⟩ := one (finitePlaceInclusion₂ w (cpt w a)) fun v => AdelicRules.cpt_jF_of_ne (Op.Cl.pl_ne_of_mem_tame X t.1 v) _
    exact ⟨⟨_, i⟩, (m _).2 ⟨1, by simp [e], by simp [h.1 w t _ (k w)]⟩, rfl⟩
  · rw [← Op.Cl.rep_tame X 𝒱 (a := u.1) fun v => by rw [← e, AdelicRules.cpt_part, if_neg (nt v)]]; rfl
  · simpa [map_π, nt] using inJ _ (l k) v
  · have := prod {X.pl v} _ (mem _ (inJ _ (neb v k).1))
    rwa [AdelicRules.part_part, Set.singleton_inter_of_mem (s := (tame p K)ᶜ) (nt v), ← AdelicRules.localEmbedding_cpt_eq_part, atP_eq, AdelicRules.component_localEmbedding₃] at this

end ArtinSoluble.L.Multivectors.LocalComponents
