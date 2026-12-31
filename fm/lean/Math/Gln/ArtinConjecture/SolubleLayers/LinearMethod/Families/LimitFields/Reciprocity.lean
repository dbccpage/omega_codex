import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.HeckeCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Functions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
namespace ArtinSoluble.L.Fam.Hecke
open Filter Topology
open Z (IsFieldSeq IsSetSeq)
variable {p : ℕ} [hp : Fact p.Prime] (B : Base p) {L : LimitField p} {G : ℕ → Subgroup GQ}

theorem toAbsoluteGalois_dec (g : 𝔾 p) (s) : toAbsoluteGalois p (B.dec g s) = B.toZ.loc (toAbsoluteGalois p g) s := by
  rw [← one_mul (toAbsoluteGalois p g), B.toZ.loc_mul_left]; simp [B.dec_apply, B.dec₀_eq]

theorem loc_seq (e : ℕ → GQ) (s : ℕ → PadicAbsoluteGaloisGroup₂ p) :
    ofSeq p (fun m => B.toZ.loc (e m) (s m)) = (ofSeq p e)⁻¹ * ofSeq p (fun m => B.toZ.loc 1 (s m)) * ofSeq p e := by
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (funext fun m => by simp [← B.toZ.loc_mul_left])

theorem ofSeq_loc (e : ℕ → GQ) (s) : ofSeq p (fun m => B.toZ.loc (e m) s) = B.dec (ofSeq p e) s := by
  rw [loc_seq, B.dec_apply, B.dec₀_eq]; rfl

theorem ofSeq_inducedPlace (e : ℕ → GQ) : Place.ofSeq p (fun m => B.toZ.inducedPlace (e m)) = B.place (ofSeq p e) := by
  rw [B.place_eq, ← map_inv]
  exact ((Place.ofSeq_smul e⁻¹ fun _ => B.toZ.inducedPlace 1).trans (congrArg _ (funext fun m => by simp [← B.toZ.inducedPlace_mul]))).symm

theorem dec_change (g a : 𝔾 p) (s) : B.dec a s = (g⁻¹ * a)⁻¹ * B.dec g s * (g⁻¹ * a) := by simp [B.dec_apply, mul_assoc]

theorem eventually_fld (hG : IsFieldSeq L.toSubgroup G) {g : 𝔾 p} {e : ℕ → GQ} (h : g⁻¹ * ofSeq p e ∈ L.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, ∀ s, s ∈ (B.fld L g).fixingSubgroup ↔ B.toZ.loc (e m) s ∈ G m := Z.los fun s => by
  obtain ⟨t, q⟩ := B.toZ.exists_dec 1 (Z.ofSeq_mem_D (v := fun _ => B.toZ.inducedPlace 1) (.of_forall fun m => (B.toZ.mem_D_inducedPlace 1).2 ⟨s m, rfl⟩))
  obtain ⟨U, o, hU⟩ := ((map_continuous (B.toZ.locHom 1)).isClosedEmbedding (B.toZ.loc_injective 1)).isOpen_iff.1 (B.fld L g).fixingSubgroup_isOpen
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (map_one (B.toZ.locHom 1) ▸ hU.ge (one_mem _))
  have a := (Z.toGQ_ofSeq_mem_iff_eventually (p := p) V.toOpenSubgroup ((fun _ => B.toZ.locHom 1 t)⁻¹ * fun m => B.toZ.locHom 1 (s m))).1 (by
    rw [map_mul, map_inv, inv_mul_eq_one.2 (by exact q), map_one]; exact one_mem _)
  have b : t ∈ (B.fld L g).fixingSubgroup ↔ ∀ᶠ m in NatHyperfilter, B.toZ.loc (e m) (s m) ∈ G m := by
    rw [← hG, loc_seq, ← q, ← B.dec₀_eq, ← B.dec_apply, dec_change B g, mul_mem_cancel_right h, mul_mem_cancel_left (inv_mem h),
      B.fixingSubgroup_fld]; rfl
  filter_upwards [a, eventually_imp_distrib_left.2 b.1, Z.los_eventually_imp fun k => .of_forall fun _ => b.2 k] with m a b c
  have : t⁻¹ * s m ∈ (B.fld L g).fixingSubgroup := hU.le (by rw [Set.mem_preimage, map_mul, map_inv]; exact hV a)
  rw [← Iff.intro b c, ← mul_mem_cancel_right (y := t) this, mul_inv_cancel_left]

theorem setSeq_p : IsSetSeq (pPlaces p) fun _ => {v | v.char = p} := fun v =>
  (Eq.congr_left (Place.char_ofSeq v)).trans Germ.coe_eq

theorem eventually_reps (hG : IsFieldSeq L.toSubgroup G) {e : B.PrimesAboveP L → ℕ → GQ} (h : ∀ v, v.emb⁻¹ * ofSeq p (e v) ∈ L) :
    ∀ᶠ m in NatHyperfilter, (∀ w : QPlace, w.char = p → ∃ v, w ∈ Z.primeOf (G m) (B.toZ.inducedPlace (e v m))) ∧
      ∀ v v', B.toZ.inducedPlace (e v' m) ∈ Z.primeOf (G m) (B.toZ.inducedPlace (e v m)) → v = v' := by
  have pr : ∀ v, B.pr L (ofSeq p (e v)) = v := fun v => (B.pr_eq_iff_exists_mul.2 ⟨1, _, h v, by simp⟩).symm.trans v.prime_of_embedding_eq
  have : Nonempty QPlace := ⟨B.v₀⟩
  refine .and (Z.los_eventually_forall fun w c => ?_) (eventually_all.2 fun v => eventually_all.2 fun v' => Z.los_eventually_imp fun k => .of_forall fun _ => ?_)
  · obtain ⟨g, -, q⟩ := B.exists_place ((setSeq_p w).2 c)
    exact ((hG.prime (fun m => B.toZ.inducedPlace (e (B.pr L g) m)) w).1 (by rw [ofSeq_inducedPlace, ← q, ← B.pr_eq_iff_place_mem_prime, pr])).mono fun m k => ⟨_, k⟩
  · have := (hG.prime _ _).2 k
    rwa [ofSeq_inducedPlace, ofSeq_inducedPlace, ← B.pr_eq_iff_place_mem_prime, pr, pr] at this

theorem eventually_prod (hG : IsFieldSeq L.toSubgroup G) (H : OpenSubgroup GQ) {ι : Type} [Fintype ι] (g : ι → 𝔾 p)
    (b : Function.Bijective fun i => (g i : 𝔾 p ⧸ L.toSubgroup)) : ∀ᶠ m in NatHyperfilter, ∀ f : GQ → ℂ_[p], (∀ a b, a⁻¹ * b ∈ H → f a = f b) →
      (∀ a b, a⁻¹ * b ∈ G m → f a = f b) → ∏ᶠ σ : GQ ⧸ G m, f σ.out = ∏ i, f (toAbsoluteGalois p (g i)) := by
  choose e he using fun i => LimitField.exists_ofSeq (L ⊓ H.comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous) (g i)
  have q : ∀ i, (g i : 𝔾 p ⧸ L.toSubgroup) = ofSeq p (e i) := fun i => QuotientGroup.eq.2 (he i).1
  have k : ∀ i s, (g i : 𝔾 p ⧸ L.toSubgroup) = ofSeq p s ↔ ∀ᶠ m in NatHyperfilter, (e i m : GQ ⧸ G m) = s m := fun i s => by
    simp only [q, QuotientGroup.eq, ← map_inv, ← map_mul]; exact hG _
  have a : ∀ i, ∀ᶠ m in NatHyperfilter, (toAbsoluteGalois p (g i))⁻¹ * e i m ∈ H := fun i => (Z.toGQ_ofSeq_mem_iff_eventually (p := p) H ((fun _ => (toAbsoluteGalois p (g i))⁻¹) * e i)).1 (by
    rw [map_mul]; change toAbsoluteGalois p (ofAbsGaloisRat p (toAbsoluteGalois p (g i))⁻¹ * _) ∈ H
    simpa using show toAbsoluteGalois p _ ∈ H from (he i).2)
  have inj : ∀ᶠ m in NatHyperfilter, ∀ i j, (e i m : GQ ⧸ G m) = e j m → i = j := eventually_all.2 fun i => eventually_all.2 fun j =>
    Z.los_eventually_imp fun h => .of_forall fun _ => b.1 (((k ..).2 h).trans (q j).symm)
  have sur : ∀ᶠ m in NatHyperfilter, ∀ s : GQ, ∃ i, (e i m : GQ ⧸ G m) = s := Z.los fun s =>
    (b.2 (ofSeq p s)).elim fun i h => ((k ..).1 h).mono fun _ h => ⟨i, h⟩
  filter_upwards [eventually_all.2 a, inj, sur] with m a inj sur f h1 h2
  rw [← finprod_eq_prod_of_fintype]
  exact (finprod_eq_of_bijective (fun i => (e i m : GQ ⧸ G m)) ⟨inj, QuotientGroup.mk_surjective.forall.2 sur⟩ fun i =>
    (h1 _ _ (a i)).trans (h2 _ _ (QuotientGroup.eq.1 (by simp)))).symm

variable {B} in
theorem _root_.ArtinSoluble.L.Fam.IsLift.exists_fixed {χ : Ch L} {χ' k} (h : IsLift B χ χ' k) : ∃ (G : _) (α : _) (n : ℕ), 0 < n ∧ ArtinSoluble.C.IsAlg B.toZ G α k ∧
    ∀ x : L.toSubgroup, toAbsoluteGalois p x ∈ G → α (toAbsoluteGalois p x) ^ n = (χ x : ℂ_[p]) ^ n := by
  obtain ⟨G, hG, -⟩ := Cheb.exists_seq L
  obtain ⟨n, n0, e⟩ := h.pow
  obtain ⟨m, a⟩ := ((h.alg G hG).and (e G hG)).exists
  exact ⟨_, _, n, n0, a⟩

variable {B} in
theorem _root_.ArtinSoluble.L.Fam.IsLift.wt_comp {χ : Ch L} {χ' k} (h : IsLift B χ χ' k) (g : 𝔾 p) (s : PadicAbsoluteGaloisGroup₂ p) :
    wt (B.comp g χ) (s.toAlgHom.comp (B.fld L g).val) = k (toAbsoluteGalois p (B.dec₀ s * g)) := by
  obtain ⟨G, α, n, n0, a, e⟩ := h.exists_fixed
  refine (wt_of_isAlg B.toZ a (toAbsoluteGalois p g) (χ.comp (B.loc L g)) n0 (fun s => ?_) s).trans ?_
  · rw [← toAbsoluteGalois_dec]; exact e (B.loc L g s)
  · simp [← toAbsoluteGalois_dec, B.dec_apply, mul_assoc]

variable [B.Over L.toSubgroup]

theorem prod_finite {A : Type} [CommGroup A] [Finite A] (f : L.toSubgroup →* A) (l : IsLocallyConstant f) (u : Z.UnrOut (pPlaces p) f) :
    ∏ v : B.PrimesAboveP L, f (B.loc L v.emb (art _ (primeUnit₄ _))) = 1 := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨G, hG, o⟩ := Cheb.exists_seq L
  obtain ⟨f', lc, q⟩ := Z.exists_locallyConstant_seq l
  replace q : ∀ s (g : L.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, f' m (s m) = f g := by rintro s ⟨_, h⟩ rfl; exact q s h
  choose e he using fun v : B.PrimesAboveP L => L.exists_ofSeq v.emb
  have mul : ∀ᶠ m in NatHyperfilter, ∀ a ∈ G m, ∀ b ∈ G m, f' m (a * b) = f' m a * f' m b := Z.los_eventually_forall fun a ha => Z.los_eventually_forall fun b hb => by
    rw [← hG] at ha hb
    filter_upwards [q a ⟨_, ha⟩ rfl, q b ⟨_, hb⟩ rfl, q (a * b) (⟨_, ha⟩ * ⟨_, hb⟩) (map_mul ..)] with m x y z
    rw [x, y, ← map_mul]; exact z
  have : Nonempty QPlace := ⟨B.v₀⟩
  have unr : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char ≠ p → ∀ i ∈ G m, i ∈ v.I → f' m i = 1 := Z.los_eventually_forall fun v n => Z.los_eventually_forall fun i m => Z.los_eventually_imp fun I =>
    (q i ⟨_, (hG _).2 m⟩ rfl).mono fun _ h => h.trans (u _ ((setSeq_p.not_mem v).2 n) _ (Z.ofSeq_mem_I I))
  have le : ∀ᶠ m in NatHyperfilter, G m ≤ B.E := IsFieldSeq.le (L := B.LimitFieldOfE) (G := fun _ => B.E) (Z.toGQ_ofSeq_mem_iff_eventually B.E) hG (Base.Over.le_E (L := L.toSubgroup))
  refine (eventually_const (f := (NatHyperfilter : Filter ℕ))).1 ?_
  filter_upwards [setSeq_p.isFinPl (L := L) hG (isLevel_pPlaces _).1, o, mul, unr, le, eventually_reps B hG he, eventually_all.2 fun v => eventually_fld B hG (he v), eventually_all.2 fun v : B.PrimesAboveP L =>
    q _ (⟨_, he v⟩⁻¹ * B.loc L v.emb (art _ (primeUnit₄ _)) * ⟨_, he v⟩) ((ofSeq_loc B (e v) (art v.K (primeUnit₄ _))).trans (dec_change B v.emb _ _))]
    with m fin o mul unr le r fld val
  rw [← prod_loc_artin_eq_one B.toZ (χ := f' m) o.1 le
    { cont := (lc m).continuous.continuousOn, one := by simpa using mul 1 (one_mem _) 1 (one_mem _), mul, unr }
    (fun v : B.PrimesAboveP L => v.K) (e · m) fld r.1 r.2 fin]
  exact Finset.prod_congr rfl fun v _ => by rw [val, map_mul, map_mul, map_inv, inv_mul_cancel_comm]

theorem prod_mem_open {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T1Space A] (χ : L.toSubgroup →ₜ* A)
    {V : Subgroup A} (o : IsOpen (V : Set A)) (u : ∀ w ∉ pPlaces p, ∀ g : L.toSubgroup, g.1 ∈ w.I → χ g ∈ V) :
    ∏ v : B.PrimesAboveP L, B.comp v.emb χ (primeUnit₄ _) ∈ V := by
  have := QuotientGroup.discreteTopology o
  let f := (QuotientGroup.mk' V).comp χ.toMonoidHom
  have l : IsLocallyConstant f := (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp χ.continuous)
  have : Finite f.range := l.range_finite
  have := congrArg f.range.subtype (prod_finite B f.rangeRestrict (.desc _ Subtype.val l Subtype.val_injective)
    fun w n g m => Subtype.ext ((QuotientGroup.eq_one_iff _).2 (u w n g m)))
  rw [map_prod] at this
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_prod]; exact this

theorem prod_mem_closed (χ : Ch L) {V : Subgroup ℂ_[p]ˣ} (c : IsClosed (V : Set ℂ_[p]ˣ))
    (u : ∀ w ∉ pPlaces p, ∀ g : L.toSubgroup, g.1 ∈ w.I → χ g ∈ V) : ∏ v : B.PrimesAboveP L, B.comp v.emb χ (primeUnit₄ _) ∈ V := by
  by_contra n
  have b := Units.isEmbedding_val₀.basis_nhds (x := (1 : ℂ_[p]ˣ)) Metric.nhds_basis_closedBall
  obtain ⟨r, r0, hr⟩ := b.mem_iff.1 ((c.isOpen_compl.preimage (continuous_div_left' (∏ v : B.PrimesAboveP L, B.comp v.emb χ (primeUnit₄ _)))).mem_nhds (x := 1)
    (by rwa [Set.mem_preimage, div_one]))
  obtain ⟨ε, e0, e1⟩ := exists_between (lt_min r0 one_pos)
  rw [lt_min_iff] at e1
  have o := (Pow.nearOne ℂ_[p] e0.le e1.2).isOpen_of_mem_nhds (b.mem_iff.2 ⟨ε, e0, fun x h => mem_closedBall_iff_norm.1 h⟩)
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup.1 (prod_mem_open B χ (Subgroup.isOpen_mono le_sup_right o) fun w n g m => Subgroup.mem_sup_left (u w n g m))
  exact @hr z (mem_closedBall_iff_norm.2 (le_trans hz e1.1.le)) (by simpa [← e] using hy)

theorem eventually_root : ∀ᶠ x : ℂ_[p]ˣ in 𝓝 1, IsOfFinOrder x → x = 1 :=
  (Metric.tendsto_nhds.1 (Units.continuous_val.tendsto 1) (p : ℝ)⁻¹ (by simpa using hp.out.pos)).mono fun x h f =>
    let ⟨_, n0, e⟩ := (Units.isOfFinOrder_val.2 f).exists_pow_eq_one
    Units.ext (Pow.eq_one_of_pow p n0.ne' (by simpa [dist_eq_norm] using h) e)

variable {B} in
theorem _root_.ArtinSoluble.L.Fam.IsLift.fin_prod {χ : Ch L} {χ' k} (h : IsLift B χ χ' k) : IsOfFinOrder (∏ v : B.PrimesAboveP L, B.comp v.emb χ (primeUnit₄ _)) := by
  have : DiscreteTopology (CommGroup.torsion ℂ_[p]ˣ) := discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 (by
    rintro _ rfl
    exact ((continuous_subtype_val.tendsto (1 : CommGroup.torsion ℂ_[p]ˣ)).eventually eventually_root).mono fun x h => Subtype.ext (h x.2)))
  refine prod_mem_closed B χ (V := CommGroup.torsion ℂ_[p]ˣ) Subgroup.isClosed_of_discrete fun w n g m => ?_
  obtain ⟨G, α, a, a0, al, e⟩ := h.exists_fixed
  obtain ⟨o, ν, c, wt, q⟩ := Z.PadicHeckeCharacter.isAlg_iff.1 al
  have := G.quotient_finite_of_isOpen o
  obtain ⟨N, N0, -, hN⟩ := G.exists_pow_mem_of_index_ne_zero G.index_ne_zero_of_finite (toAbsoluteGalois p g)
  rw [← map_pow, ← Subgroup.coe_pow] at hN
  obtain ⟨F, _, rfl⟩ := ArtinSoluble.C.Zeta.exists_field o
  refine IsOfFinOrder.of_pow (Units.isOfFinOrder_val.1 (.of_pow ?_ a0.ne')) N0.ne'
  rw [← map_pow, ← e _ hN, ← q _ hN]
  refine (P.toPadicComplex₂.toMonoidHom.isOfFinOrder ?_).pow
  obtain h | ⟨v, n, I⟩ := R.Setting.Aux.toAbsGaloisRat_eq_one_or_mem_inertia (g := (g ^ N).1) n (w.I.pow_mem m N)
  · rw [h, c.one]; exact .one
  · exact (P.padicLogarithm_eq_zero_iff (Z.PadicHeckeCharacter.char_norm o c hN)).1 (wt.padicLog_inertia_eq_zero c n hN I)

end ArtinSoluble.L.Fam.Hecke
