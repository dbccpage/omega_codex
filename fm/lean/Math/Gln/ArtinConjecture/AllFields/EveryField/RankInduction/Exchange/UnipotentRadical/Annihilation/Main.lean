import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.StalkScalars
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.ModularAnnihilation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.FrobeniusReciprocity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open CategoryTheory Filter Topology Function Sh _root_.ArtinAllFields.Cx Lc
open HeckeOperators (put)
open BruhatCochains (localIdele)
open ArtinSoluble.Z.K (cob)
variable {p N M : ℕ} [hp : Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {B B' : Blk N M K}

theorem exists_comb {ι : Type} [Fintype ι] {u w : ι → R} {Δ : R} (h : ∀ i, w i - u i ∣ Δ) (r : ι → ℕ) (k e : ℕ) :
    ∃ c d, Δ ^ ((∑ i, p ^ r i) * k * e) = c * (∏ i, (u i ^ p ^ r i - w i ^ p ^ r i)) ^ k + p ^ e * d := by
  let f := Ideal.Quotient.mk (.span {(p : R)})
  have z : f p = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl
  have : f ((∏ i, (u i ^ p ^ r i - w i ^ p ^ r i)) ^ k) ∣ f (Δ ^ ((∑ i, p ^ r i) * k)) := by
    simp only [pow_mul, ← Finset.prod_pow_eq_pow_sum, map_pow, map_prod]
    refine pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_) k
    obtain ⟨c, q⟩ := exists_add_pow_prime_pow_eq hp.1 (u i - w i) (w i) (r i)
    rw [sub_add_cancel] at q
    simpa [-map_natCast, q, z] using pow_dvd_pow_of_dvd (map_dvd f (neg_dvd.2 (h i))) (p ^ r i)
  rw [pow_mul _ _ e]
  generalize Δ ^ ((∑ i, p ^ r i) * k) = x at this
  generalize (∏ i, (u i ^ p ^ r i - w i ^ p ^ r i)) ^ k = D at this
  obtain ⟨c, q⟩ := Ideal.Quotient.mk_surjective.exists.1 this
  obtain ⟨d, q⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (q.trans (map_mul f D c).symm))
  obtain ⟨b, s⟩ := sub_dvd_pow_sub_pow x (p * d) e
  exact ⟨c * b, d ^ e, by linear_combination s + b * q⟩

theorem exists_factor {U V W : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (q : U →ₗ[R] V) (su : Surjective q) (β : U →ₗ[R] W)
    (z : ∀ f, q f = 0 → β f = 0) : ∃ γ : V →ₗ[R] W, ∀ f, γ (q f) = β f :=
  ⟨(LinearMap.ker q).liftQ β z ∘ₗ (q.quotKerEquivOfSurjective su).symm.toLinearMap, fun f => congrArg ((LinearMap.ker q).liftQ β z) (q.quotKerEquivOfSurjective_symm_apply su f)⟩

theorem not_big {g : GA K N} : ¬ Big B g ↔ ∃ v ∈ B.V, Small (evG v g) := by
  simp only [Big, not_forall, not_not, exists_prop, RingHom.map_det]; rfl

variable (h : Halves p B B')
include h

theorem isPara : IsParabolicSubgroup B.V ((Par.blockParabolicSubgroup₃ B').comap (part (wild p K))) := ⟨Par.isClosed_parabolic.preimage (continuous_part _), fun _ m => Par.borel_le_parabolic (BorelIwasawa.part_mem_borel m _),
  fun g m v hv => by simpa [h.le hv] using up_of_tri (.inr (le_self_add.trans (h.snd v).ge)) m⟩

theorem not_big_mul [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ) : ∀ g ∈ {g | ¬ Big B g}, ∀ b ∈ parRel X (wild p K) δ B, g * b.1 ∈ {g | ¬ Big B g} :=
  fun g n b ⟨_, t, _⟩ => not_big.2 ((not_big.1 n).imp fun v k => ⟨k.1, by simpa [h.le k.1] using (k.2.mul h.even (up_of_tri (.inl (h.fst v)) (Par.tri_mem t))).1⟩)

theorem isClosed_not_big : IsClosed {g | ¬ Big B g} := IsOpen.isClosed_compl (s := {g | Big B g}) <| isOpen_iff_eventually.2 fun _ b =>
  ((finite_wild p K).subset h.le).eventually_all.2 fun v hv => ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp (Units.continuous_val.matrix_submatrix _ _).matrix_det).continuousAt.eventually_ne (b v hv)

set_option maxHeartbeats 600000 in
theorem kill_term (J J₀ : Subgroup (GA K M)) {𝒱 : Set (Af K)ˣ} (h𝒱 : 𝒱 ∈ 𝓝 1) : ∃ 𝒲 ∈ 𝓝 (1 : (Af K)ˣ), ∀ e k : ℕ, ∃ n : ℕ,
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (δ δ' : Fin N → (Af K)ˣ →* Rˣ) (Δ : R), IsChar p (wild p K) δ → IsChar p (wild p K) δ' → UnipotentRadical₂.IsSwap p B B' δ δ' →
      (∀ v ∈ B.V, ∀ I, NotBig I → ∃ a ∈ 𝒲, gap B δ v I a ∣ Δ) → ∀ π π' : Rep.{0} R (GA K M), IsTerm X B.V J J₀ 𝒱 π → IsSmoothRep π' → (∀ y : π', (p : R) ^ e • y = 0) →
      ∀ φ : (Sh.par X (wild p K) δ B).obj π →ₗ[R] List (GA K N) → π', BigCellCochains.IsCoch (parRel X (wild p K) δ' B') (k + 1) φ → (∀ f s, cob (φ f) s = 0) →
      (∀ f, (∀ a, ¬ Big B a → f.1 a = 0) → ∀ s, φ f s = 0) → ∃ β : (Sh.par X (wild p K) δ B).obj π →ₗ[R] List (GA K N) → π', BigCellCochains.IsCoch (parRel X (wild p K) δ' B') k β ∧
        (∀ f, β f [] = 0) ∧ (∀ f, (∀ a, ¬ Big B a → f.1 a = 0) → β f = 0) ∧ ∀ f s, Δ ^ n • φ f s = cob (β f) s := by
  have fin := (finite_wild p K).subset h.le
  have q := isPara h
  have p0 := hp.1.ne_zero
  have cz (v : Pl K) : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨𝒴, nh, pts⟩ := exists_pts X fin J J₀ h𝒱
  have : ∀ᶠ a : (Af K)ˣ in 𝓝 1, ∀ v ∈ B.V, ∃ x : (v.adicCompletion K)ˣ, ‖x.1 - 1‖ < ‖(p : v.adicCompletion K)‖ ∧ fl X v x = part {v} a := fin.eventually_all.2 fun v _ => by
    have : Tendsto (fun a : (Af K)ˣ => ‖(evU v (mix X.P (a⁻¹, a))).1 - 1‖) (𝓝 1) (𝓝 0) := 
      ((Units.continuous_val.comp ((continuous_evalUnits v).comp ((continuous_mix X.P).comp (continuous_inv.prodMk continuous_id)))).sub (continuous_const (y := 1))).norm.tendsto' _ _ (by simp)
    exact (this.eventually_lt_const (norm_pos_iff.2 (Nat.cast_ne_zero.2 p0))).mono fun a l => ⟨_, l, by by_cases o : v ∈ X.P <;> simp [fl, o, BruhatCochains.localIdele_evU]⟩
  refine this.exists_mem.imp fun 𝒲 ⟨o, h𝒲⟩ => ⟨o, fun e k => ?_⟩
  obtain ⟨m, d⟩ := exists_deep p e K
  obtain ⟨ι, _, v, I, hv, nb, all⟩ : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Pl K) (I : ι → Finset (Fin N)), (∀ i, v i ∈ B.V) ∧ (∀ i, NotBig (I i)) ∧
      ∀ w ∈ B.V, ∀ J, NotBig J → ∃ i, v i = w ∧ I i = J :=
    have := fin.fintype
    ⟨B.V × {I : Finset (Fin N) // NotBig I}, inferInstance, (·.1), (·.2), (·.1.2), (·.2.2), fun w a J b => ⟨(⟨w, a⟩, ⟨J, b⟩), rfl, rfl⟩⟩
  have cα : Continuous fun a => (q.α a).1 := continuous_of_val (f := (Subgroup.subtype _).comp q.α) (by
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, q.val_α]; fun_prop)
  choose r hr using fun i => (eventually_roots (F := (v i).adicCompletion K) p0 (by
    rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap K _)]
    exact (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v i) (p : K)).trans_lt (mem_wild.1 (h.le (hv i)))) (pow_ne_zero e p0) d.ne
    (inter_mem (nh _) (((isOpen_cong (p := 1)).preimage (cα.comp (BruhatCochains.continuous_localIdele₅ (v i)))).mem_nhds (by simp)))).exists
  refine ⟨(∑ i, p ^ r i) * (k + 1) * e, fun R _ _ δ δ' Δ ch ch' sw dv π π' tm sm tor φ co cl van => ?_⟩
  choose a ha dv using fun i => dv _ (hv i) _ (nb i)
  choose x lt ex using fun i => h𝒲 _ (ha i) _ (hv i)
  choose y hy z hz ey ez using fun i => hr i _ (lt i)
  obtain ⟨ps, 𝒦, pts⟩ := pts e m d R ch.nil π tm
  have := pts.free
  obtain ⟨A, smA, rel, exA⟩ := Par.exists_rep X (finite_wild p K) ch'.nil ch'.smooth (h.same.le.trans h.le) sm
  obtain ⟨κ, res, su, ker⟩ := exists_res X (finite_wild p K) ch.nil ch.smooth h.le pts.sm (not_big_mul X h δ)
  have ker0 (f) : res f = 0 ↔ ∀ a, ¬ Big B a → f.1 a = 0 := by simpa only [Submodule.bot_smul, Submodule.mem_bot, Set.mem_setOf] using ker ⊥ f
  obtain ⟨rt, hrt⟩ := BigCellCochains.exists_retr _ q.closed
  have rel' (b) {g r} (m : (b.1, g, r) ∈ parRel X (wild p K) δ' B') (w) : A b w = r • π'.ρ g w := ((rel _ m).2 w).symm
  have rad (t) : B'.IsTri X (q.ν t).1 1 1 := Par.isTri_iff.2 fun w => by
    have z (i j : Fin N) (l : N / 2 ≤ i.1 ∨ j.1 < N / 2) : (evG w (q.ν t).1).val i j = if i = j then 1 else 0 := by
      have : t.1 i j = 0 := l.elim (fun l => by simpa [E, l.not_gt] using congrFun₂ t.2.1.symm i j) fun l => by simpa [E, l] using congrFun₂ t.2.2.1 i j
      simp [val_evalGL, q.val_ν, this, Matrix.one_apply]
    refine ⟨fun i j l => have := (Par.lab_lt_lab_iff.1 l).1; (z i j (by omega)).trans (if_neg this.ne'), ?_, fun i => by simp [Par.dl, z i i (le_or_gt _ _)]⟩
    rw [map_one]
    exact (ite_eq_right_iff.2 fun _ => Matrix.ext fun i j => (z _ _ (.inl (by simp [Blk.idx, h.snd, add_assoc]))).trans (if_congr (Par.idx_mono B' w).injective.eq_iff rfl rfl)).symm
  have smX (Q : Subgroup (GA K N)) (f : indSub (parRel X (wild p K) δ B) π) : ∀ᶠ g : Q in 𝓝 1, indRho _ π g.1 f = f := by
    have c : Continuous fun g : Q => g.1 := continuous_subtype_val
    have := (c.tendsto' 1 1 rfl).eventually (BigCellCochains.isSm_ind₂ (parRel X (wild p K) δ B) π f)
    exact this
  have un : ∀ b ∈ parRel X (wild p K) δ B, IsUnit b.2.2 := fun b ⟨_, _, e⟩ => ⟨_, e.symm⟩
  obtain ⟨β, cβ, vβ, dβ⟩ := kill_mod (X := .of ((indRho (parRel X (wild p K) δ B) π).comp ((Par.blockParabolicSubgroup₃ B').comap (part (wild p K))).subtype)) (Y := .of A) (α := q.α) (k := k)
    (a := fun i => localIdele (v i) (y i ^ m)) (b := fun i => localIdele (v i) (z i ^ m)) (y := fun i => (∏ j, δ (half₂ j) (fl X (v i) (y i ^ m))).val)
    (χ := fun i => ∏ j ∈ I i with ¬ B.Has (v i) j.1, δ j (fl X (v i) (y i ^ m))) (ψ := fun i => ∏ j ∈ I i with ¬ B.Has (v i) j.1, δ j (fl X (v i) (z i ^ m)))
    (φ := fun f => φ f) (q.isRad p0) (pow_ne_zero e p0) ⟨e, rfl⟩
    ⟨q.cen, fun i t t' eq => by
      have : (localIdele (v i) (y i ^ m)).1 = (p ^ e : ℕ) * ((localIdele (v i) (z i ^ m)).1 - 1) + 1 := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
        simp only [map_add, map_mul, map_natCast, map_sub, map_one, ← val_evalUnits]
        obtain rfl | n := eq_or_ne w (v i)
        exacts [by simpa only [BruhatCochains.evU_localIdele] using ez i, by simp [n]]
      rw [q.α_ν] at eq ⊢
      rw [(q.isRad p0).inj eq, this, add_smul, mul_smul, sub_smul, one_smul, Nat.cast_smul_eq_nsmul],
      (cong 1 K N).comap (Subgroup.subtype _), q.shrink.imp fun c s => ⟨q.closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_cong,
        fun i => by simp only [map_pow]; exact ⟨pow_mem (by exact (hy i).2) m, pow_mem (by exact (hz i).2) m⟩, s⟩⟩
    (pts.cut.sheaf un (isClosed_not_big h) (not_big_mul X h δ) _ fun b g n =>
      not_big.2 ((not_big.1 n).imp fun v k => ⟨k.1, by rw [map_mul]; exact (k.2.mul h.even (q.up _ b⁻¹.2 v k.1)).2⟩))
    (smX _)
    ⟨fun w => ((smA w).eventually_eq 1).mono fun _ e => e.trans (by simp), fun t w => (rel' _ (g := 1) (r := 1)
      ((Par.mem_rel (h.same ▸ fin)).2 ⟨_, Par.tri_on (rad t) (h.same.le.trans h.le), by rw [BorelIwasawa.wt_part]; simp⟩) w).trans (by simp)⟩
    (fun i w => by
      obtain ⟨c, m⟩ := d.rel_big X δ h sw (hv i) (y i)
      rw [← q.alpha_localIdele_eq_put (hv i)] at m
      exact (rel' _ m w).trans (by rw [add_smul, mul_smul, tor, add_zero, map_one]; rfl))
    (Set.forall_mem_image2.2 fun g n k hk => by
      obtain ⟨w, hw, s⟩ := not_big.1 n
      obtain ⟨J, nb, sc⟩ := pts.scalar X δ d h q hw s hk
      obtain ⟨i, rfl, rfl⟩ := all w hw J nb
      exact ⟨i, sc _ (hy i).1, sc _ (hz i).1⟩)
    ⟨_, continuous_subtype_val⟩ rt (fun _ _ => rfl) hrt
    ⟨fun _ _ => congrFun (map_add φ _ _), fun _ _ => congrFun (map_smul φ _ _), fun _ => co.len _ _ (by simp), co.len, co.lc,
      fun b f s => (exA _ b.2).elim fun _ m => (co.eqv _ m f s).trans (rel' b m _).symm⟩ cl res su
    (fun f => by
      rw [Nat.cast_pow, ← mem_mult]
      exact Set.forall_mem_image2.trans ((forall₂_congr fun g _ => pts.ker (f.1 g)).trans (ker _ f).symm))
    (by rwa [Nat.cast_pow]) fun f z => van f ((ker0 f).1 z)
  obtain ⟨c, c', eq⟩ := exists_comb (p := p) (u := fun i => ∏ j, (δ (half₂ j) (part {v i} (a i)) : R))
    (w := fun i => ∏ j ∈ I i with ¬ B.Has (v i) j.1, (δ j (part {v i} (a i)) : R)) dv r (k + 1) e
  simp only [ey] at dβ
  simp only [map_pow, ex, Finset.prod_pow, Units.val_pow_eq_pow_val, Units.coe_prod] at dβ
  obtain ⟨L, rfl⟩ : ∃ L : (Sh.par X (wild p K) δ B).obj π →ₗ[R] List (GA K N) → π', ⇑L = β := ⟨⟨⟨β, fun _ _ => funext (cβ.add _ _)⟩, fun _ _ => funext (cβ.smul _ _)⟩, rfl⟩
  refine ⟨c • L, ⟨fun f s n => smul_eq_zero_of_right c (cβ.len f s n), fun f T _ l => (cβ.lc f T l).comp (c • ·), fun b m f s => ?_⟩, fun f => smul_eq_zero_of_right c (cβ.nil f),
    fun f z => funext fun s => smul_eq_zero_of_right c (vβ f ((ker0 f).2 z) s), fun f s => ?_⟩
  · obtain ⟨n, eA⟩ := rel b m
    have := congrArg (c • ·) (cβ.eqv ⟨b.1, n⟩ f s)
    exact this.trans (((A ⟨b.1, n⟩).map_smul c (L f s)).symm.trans (eA _).symm)
  · rw [eq, add_smul, mul_smul, mul_smul, tor, add_zero]; exact (congrArg (c • ·) (dβ f s)).trans (ArtinSoluble.Z.K.cob_smul c).symm

theorem descend [Algebra ℤ_[p] R] {δ δ' : Fin N → (Af K)ˣ →* Rˣ} (ch : IsChar p (wild p K) δ) {π₀ π π' : Rep.{0} R (GA K M)} {𝔟 : Ideal R} {q : π₀ ⟶ π} (sm : IsSmoothRep π₀)
    (red : Red 𝔟 q.hom.toLinearMap) (tor : ∀ b ∈ 𝔟, ∀ y : π', b • y = 0) {k} {β : (Sh.par X (wild p K) δ B).obj π₀ →ₗ[R] List (GA K N) → π'}
    (co : BigCellCochains.IsCoch (parRel X (wild p K) δ' B') k β) (van : ∀ f, (∀ a, ¬ Big B a → f.1 a = 0) → β f = 0) : Surjective (indMap (parRel X (wild p K) δ B) q) ∧
    ∃ ψ : (Sh.par X (wild p K) δ B).obj π ⟶ (std k).obj ((Sh.par X (wild p K) δ' B').obj π'), SupportedOffBigCell ψ ∧ ∀ f, BigCellCochains.atOne ψ (indMap _ q f) = β f := by
  have su : Surjective (indMap (parRel X (wild p K) δ B) q) := fun f => (Par.par_exact X (finite_wild p K) ch.nil ch.smooth h.le q (0 : π ⟶ π) sm
    (red.surj.forall.2 fun w => (sm w).mono fun g e => (Rep.hom_comm_apply q g w).symm.trans (congrArg q.hom e)) (fun w => iff_of_true rfl (red.surj w)) f).1 rfl
  obtain ⟨κ, res, sr, ker⟩ := exists_res X (finite_wild p K) ch.nil ch.smooth h.le sm (not_big_mul X h δ)
  replace van (f) (z : ∀ a, ¬ Big B a → q.hom (f.1 a) = 0) : β f = 0 :=
    ((Submodule.comap_smul_top_of_surjective 𝔟 res sr).le.trans (sup_le (c := LinearMap.ker β) (Submodule.smul_le.2 fun b m f _ => (map_smul β b f).trans (funext fun _ => tor b m _))
      fun f (z : res f = 0) => van f fun a n => by simpa using (ker ⊥ f).1 (z ▸ zero_mem _) a n)) ((ker 𝔟 f).2 fun g n => red.ker.le (z g n))
  obtain ⟨γ, e⟩ : ∃ γ : (Sh.par X (wild p K) δ B).obj π →ₗ[R] List (GA K N) → π', ∀ f, γ (indMap _ q f) = β f :=
    exists_factor (indMap (parRel X (wild p K) δ B) q).toLinearMap su β fun f z => van f fun a _ => congrArg (·.1 a) z
  obtain ⟨ψ, rfl⟩ := (BigCellCochains.cpt_par X (wild p K) δ' (h.same ▸ (finite_wild p K).subset h.le : B'.V.Finite)).frob (k := k) Par.isSmoothRep_ind_obj (φ := γ)
    ⟨su.forall.2 fun f => e f ▸ co.len f, su.forall.2 fun f => e f ▸ co.lc f, fun b m => su.forall.2 fun f s => by rw [e, ← co.eqv b m, ← e]; rfl⟩
  exact ⟨su, ψ, su.forall.2 fun f z => congrFun ((e f).trans (van f z)), e⟩

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
