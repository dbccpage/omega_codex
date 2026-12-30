import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Weights.TwoFrames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.CurveReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.FundamentalGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part03

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData exists_continuous_conj_action_on_normal)
open ProPGrothendieck.SurfaceGroupOuterActions.M (triangular_mul_entries s3O s3_X mk_cl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem exists_character_and_cocycle_on_generators {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {a b : Fin 1 → Q} (hP : ProP p Q) (f : SurfaceActionLimitTower.F2 p a b) :
    ∃ (ch : Q →* PS p Unit) (c : Q → PS p Unit), (∀ I, (Continuous fun y => ch y I) ∧ Continuous fun y => c y I) ∧ ch (a 0) = 1 + X () ∧ ch (b 0) = 1 ∧ c (a 0) = 0 ∧ c (b 0) = 1 ∧
      ∀ y z, c (y * z) = c y + ch y * c z := by
  have sf := fz_sum_elim_of_f2 f
  obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := r1_main (σ := Unit) hP sf (Sum.elim (fun _ => !![1 + X (), 0; 0, 1]) fun _ => !![1, (p : PS p Unit); 0, 1]) fun i k l I => by
    refine ⟨(show _ ∈ s3O p Unit from ?_) I, show ‖constantCoeff _‖ < 1 from ?_⟩ <;> fin_cases k <;> fin_cases l <;> cases i <;> simp [s3_X, add_mem, A.r1_p, one_apply]
  have ra : ∀ i, ρ (a i) = _ := fun i => congrFun r2 (.inl i)
  have rb : ∀ i, ρ (b i) = _ := fun i => congrFun r2 (.inr i)
  have t : ∀ v, ρ v 1 0 = 0 ∧ ρ v 1 1 = 1 := mem_closed_submonoid_of_generators₂ hP sf ⟨⟨{v | ρ v 1 0 = 0 ∧ ρ v 1 1 = 1}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (triangular_mul_entries _ _ t).2.2 s⟩, by simp⟩
    ((mk_cl (fun I => (r1 1 0 I).1) fun _ => continuous_const).inter (mk_cl (fun I => (r1 1 1 I).1) fun _ => continuous_const)) fun i => show _ ∧ _ by cases i <;> simp [ra, rb]
  exact ⟨⟨⟨(ρ · 0 0), by simp⟩, fun x y => by simp only [map_mul]; exact (triangular_mul_entries _ _ (t y)).1⟩, fun v => (p : ℂ_[p])⁻¹ • ρ v 0 1, fun I => ⟨(r1 0 0 I).1, (r1 0 1 I).1.const_smul _⟩, by simp [ra], by simp [rb], by simp [ra],
    by simp [rb, inv_smul_eq_iff₀ (NeZero.ne (p : ℂ_[p])), Nat.cast_smul_eq_nsmul], fun x y => by simp [map_mul, (triangular_mul_entries _ _ (t y)).2.1]⟩
theorem le_FLe : CuspLoopProperties → WeightsAtPoint → CurveOrNode → NodesAtAllPoints → P1 → P2 → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.FLe := by
  intro cp wg ln kg p1 p2 fm p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ a b j π u hp cv f1 ix cj ij cπ sπ kπ li cu u1 hu op
  obtain ⟨r, ι, h1, h2, P⟩ := genusZero_FA_holds p K Ω F D hp cv
  have : T2Space Q := .of_injective_continuous ij cj
  have := cv.2.2.2.1.isIntegral
  have : j.range.Normal := kπ ▸ inferInstance
  have hP : ProP p Q := fun U o _ => ix ⟨U, o⟩
  obtain ⟨κ, ck, i1⟩ := exists_continuous_conj_action_on_normal cj ij
  have : CharZero Ω := (((algebraMap K Ω).comp (algebraMap ℚ_[p] K)).charZero_iff (RingHom.injective _)).1 inferInstance
  have χ : ∀ s : Ω ≃ₐ[F] Ω, cyclotomicCharacter Ω p s.toRingEquiv = padicCyclotomicChar (r s) := fun s =>
    CurvesBelowTowersStatements.chi_eq p ((algebraMap _ Ω).comp ι.symm.toRingHom) (r s).toRingEquiv _ <| ι.surjective.forall.2 fun c => by
      have := h2 s c ⟨s c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom (s.restrictScalars K).toAlgHom)⟩ rfl
      simpa using congrArg Subtype.val (ι.symm_apply_eq.2 this.symm)
  have hk : ∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) * q⁻¹ := fun e => (hu e).imp fun q k => ij (by rw [i1, k, χ])
  have ine : ∀ e, (∃ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W ∧ ∀ y ∈ W, W.valuation (π e y - y) < 1) → ∃ q, κ e = MulAut.conj q := by
    rintro e ⟨W, w, z⟩
    obtain ⟨e', x, y⟩ := li W w _ z
    obtain ⟨q, z⟩ := kπ.le (show e * e'⁻¹ ∈ π.ker by simp [x])
    exact ⟨q, MulEquiv.ext fun x => ij (by simp [i1, z, mul_assoc, ← mul_assoc (j x), ← y])⟩
  obtain ⟨ms, ur, nm, c4⟩ := cp p Q a b u hp hP f1 cu u1
  have ge : ∀ s ∈ Ge F, r s = 1 := fun s e1 => AlgEquiv.ext <| ι.surjective.forall.2 fun c => (h2 _ c c ((mem_fixingSubgroup_iff _).1 e1 _ (mem_algebraicClosure_iff.1 c.2)).symm).symm
  have oq : HasOpenImageGenusOne p a b (κ '' {e | π e ∈ Ge F}) := op.imp fun N hN x y z w => by
    obtain ⟨e, c, e1, e2, e3⟩ := hN x y z w
    obtain rfl : c = κ e := funext fun q => ij (by rw [e2, i1])
    exact ⟨_, ⟨e, e1, rfl⟩, e3⟩
  have j1 : ∀ q, π (j q) = 1 := fun q => kπ.ge ⟨q, rfl⟩
  have i2 : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by simp [i1])
  by_contra hn
  have nd : ∀ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → IsOneLoop (rel a b) (κ '' {e | ∀ y, π e y ∈ V ↔ y ∈ V}) := fun V v => by
    let B : Subgroup (Ω ≃ₐ[F] Ω) := ⟨⟨⟨{s | ∀ y, s y ∈ V ↔ y ∈ V}, fun x y z => (x _).trans (y z)⟩, fun _ => .rfl⟩, fun {s} x z => by rw [← x]; simp⟩
    have hB : ∀ s, s ∈ B ↔ ∀ y, s y ∈ V ↔ y ∈ V := fun _ => .rfl
    replace P := P V B v hB
    have W := wg p Q a b u hp hP f1 cu u1 _ E r B _ j π κ P cj ij cπ sπ kπ i1 ine hk (oq.imp fun N h x y z w => (h x y z w).imp fun e k => ⟨Set.image_mono (fun e => ge (π e)) k.1, k.2⟩)
    have : CompactSpace (B.comap π) := isCompact_iff_compactSpace.1 (P.cl.preimage cπ).isCompact
    obtain ⟨y, t, g, h⟩ | ⟨k, fd, kr, cm⟩ := ln p Q (B.comap π) 1 1 a b (fun _ => (rel a b)⁻¹) (j.codRestrict _ fun q => show π _ ∈ B from j1 q ▸ one_mem B) (r.comp (π.comp (Subgroup.subtype _))) (κ.comp (Subgroup.subtype _)) hp hP ms
      (cj.subtype_mk _) (fun _ _ e => ij (congrArg Subtype.val e)) (P.cr.comp (cπ.comp continuous_subtype_val)) (Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
        filter_upwards [P.nb _ univ_mem]
        rintro _ ⟨s, -, m, rfl⟩
        obtain ⟨e, rfl⟩ := sπ s
        exact ⟨⟨e, m⟩, rfl⟩)) (fun e q => ⟨Subtype.ext (i1 e q), show r (π (j q)) = 1 by rw [j1, map_one]⟩) (fun e m => ine e (P.bi _ e.2 m))
      (fun _ => ⟨u.comp invMonoidHom, cu.comp continuous_inv, by simp [u1], fun e => (hk e).imp fun q k => by simp [k, mul_assoc]⟩)
      (fun O f cf => Submodule.span_mono (by exact fun ψ ⟨x, y, m, z, w⟩ => ⟨x, y, m, z, ((continuous_subtype_val.tendsto' (1 : B.comap π) 1 rfl).eventually w).mono fun e k _ => k e.2⟩) (W O f cf))
      rfl rfl 0
    · refine ⟨y, t, g, fun D d => ⟨inv_mem_iff.1 (h D d).1, ?_⟩⟩
      rintro _ ⟨e, m, rfl⟩ k
      exact (h D d).2 _ ⟨⟨e, m⟩, rfl⟩ (by rw [map_inv, inv_mem_iff, Cyc, Subgroup.zpowers_inv]; exact k)
    refine (hn ?_).elim
    obtain ⟨k', f, fd, hf⟩ := exists_finiteDimensional_intermediateField_equiv ι h1 k fun c => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup k, kr]
      rintro ⟨_, e, rfl⟩
      exact (h2 _ _ _ (((π e).restrictScalars K).commutes c).symm).symm
    refine fm p {p} K Ω Q E F D _ j π V k' hp rfl cv cj ij cπ sπ kπ li ?_ v fd ?_
    · rintro e x ⟨_, rfl | ⟨q, rfl⟩, m⟩
      · exact ⟨1, ⟨_, .inl rfl, rfl⟩, by simp [show x = 1 from m]⟩
      obtain ⟨t, rfl⟩ := m
      obtain ⟨q', l⟩ := hk e
      have := (c4 (κ e) _ _ (ck.comp (Continuous.prodMk_right e)) l).1 t.toAdd
      exact ⟨κ e _, ⟨_, .inr ⟨κ e q * q', rfl⟩, _, by rw [map_mul, map_mul, map_inv, show κ e (u t) = _ from this]; simp only [mul_assoc, _root_.mul_inv_rev]; rfl⟩, i1 _ _⟩
    · refine cast (congrArg (SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} · _) ?_) (puncturedFundamentalGroup_TC_holds p {p} Q Q _ _ _ _ (.refl Q) f ι.symm _ _ _ continuous_id hf ?_ cm)
      · simp [cyclicClosure_conj_inv_eq_image, ← ur, ← Set.range_comp, Function.comp_def]
      rintro σ σ' c h ⟨e, x, y, z⟩
      exact ⟨⟨e, (hB _).2 x⟩, funext <| ι.surjective.forall.2 fun w => (ι.symm_apply_eq.1 (h _)).trans (h2 _ _ _ (by simp [y])), funext fun q => ij ((z q).trans (i1 _ _).symm)⟩
  have cχ : Continuous fun e => ProPGrothendieck.ck p (π e) := by
    obtain ⟨_, -, -, V, B, -, -, -, -, -, v, hB, -⟩ := C.fp_of wh_holds₂ p K Ω F D hp cv
    simp only [ProPGrothendieck.ck, χ]; exact padicCyclotomicChar_cont.comp ((P V B v hB).cr.comp cπ)
  let A : Subgroup E :=
    { carrier := {e | ∀ s, κ e (u (.ofAdd s)) = u (.ofAdd (ProPGrothendieck.ck p (π e) * s))}
      mul_mem' := fun x y s => by rw [map_mul, MulAut.mul_apply, y, x]; simp only [ProPGrothendieck.ck, χ, map_mul, Units.val_mul, mul_assoc]
      one_mem' := fun s => by simp only [ProPGrothendieck.ck, χ]; simp
      inv_mem' := fun {e} x s => (κ e).injective (by rw [x]; simp only [ProPGrothendieck.ck, χ]; simp) }
  have : CompactSpace A := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    simp only [A, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (ck.comp (Continuous.prodMk_left _)) (cu.comp (continuous_ofAdd.comp (cχ.mul continuous_const)))))
  have dc : ∀ e, ∃ (x : A) (d : Q), e = j d * x := fun e => (hk e).elim fun d h => ⟨⟨(j d)⁻¹ * e, fun s => by
    simp only [ProPGrothendieck.ck, χ]; simp [show κ e _ = _ from (c4 (κ e) _ _ (ck.comp (Continuous.prodMk_right e)) h).1 s, i2, j1, mul_assoc]⟩, d, by simp⟩
  have ax : ∀ e : A, κ e (rel a b) = u (.ofAdd (ProPGrothendieck.ck p (π e))) := fun e => by simpa [u1] using e.2 1
  obtain ⟨ch, c, k1, k2, k3, k4, k5, k6⟩ := exists_character_and_cocycle_on_generators hP f1
  let G := ((Ge F).comap (π.comp A.subtype)).map (κ.comp A.subtype)
  have g1 : ∀ e ∈ G, Continuous e ∧ e (rel a b) = rel a b := by
    rintro _ ⟨e, m, rfl⟩
    exact ⟨ck.comp (Continuous.prodMk_right e.1), (ax e).trans (by rw [ProPGrothendieck.ck, χ, ge (π e) m, map_one]; exact u1)⟩
  have g2 : HasOpenImageGenusOne p a b G := oq.imp fun N h v w x y => by
    obtain ⟨_, ⟨e, m, rfl⟩, k⟩ := h v w x y
    obtain ⟨e, d, rfl⟩ := dc e
    exact ⟨_, ⟨e, by simpa [j1] using m, rfl⟩, fun l t i => by simpa [i2] using k l t i⟩
  obtain ⟨O, hO⟩ : ∃ O : ValuationSubring K, ∀ c, c ∈ O ↔ ‖c‖ ≤ 1 := have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
    ⟨(NormedField.valuation (K := K)).valuationSubring, fun c => .rfl⟩
  refine p2 p Q a b u hp hP f1 cu u1 G ch c g1 g2 k1 k2 k3 k4 k5 k6 (p1 p Q a b u hp hP f1 cu u1 G ch c g1 g2 k1 k2 k3 k4 k5 k6 fun n =>
    kg p Q a b u hp hP f1 cu u1 K Ω F D O cv hO A (π.comp A.subtype) (κ.comp A.subtype) n (cπ.comp continuous_subtype_val) (sπ.forall.2 fun e => ?_) (ck.comp (continuous_subtype_val.prodMap continuous_id)) ax
      fun V v => ⟨(nd V v).imp fun y => .imp fun t h => ⟨h.1, fun D d => ⟨(h.2 D d).1, fun _ ⟨e, m, l⟩ => (h.2 D d).2 _ ⟨e, m, l⟩⟩⟩, fun e m => ?_⟩)
  · obtain ⟨x, d, rfl⟩ := dc e; exact ⟨x, by simp [j1]⟩
  obtain ⟨d, h⟩ := ine e ⟨V, v, m⟩
  obtain ⟨t, rfl⟩ := nm d ⟨_, by simpa [h] using (ax e).symm⟩
  exact ⟨t, h⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
