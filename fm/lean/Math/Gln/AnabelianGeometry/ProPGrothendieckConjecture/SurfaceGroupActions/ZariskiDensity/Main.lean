import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.TangentVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDenseImage

noncomputable section
namespace ProPGrothendieck.SurfaceZariskiDensity
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.A (tv)
open scoped Matrix Topology Classical
theorem zariskiDense_iff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] (hp : p ≠ 2) : SurfaceActionLimitTower.AXd p K fun _ _ h z s _ => h → (z ↔ s) := by
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π _ _ hs hpro hj hi hπ _ hk _ hH
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  have kc : ∀ e (c : Q → Q), (∀ x, j (c x) = e * j x * e⁻¹) → c = κ e := fun e c h => funext fun x => hi ((h x).trans (hκ e x).symm)
  have con : Continuous fun x : E × Q => κ x.1 x.2 := (hj.isClosedEmbedding hi).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨l, p1, p2, p3, p4⟩ := exists_dual_basis_additive_characters Y
  set x : Ix g → Q := Sum.elim a b with hx
  have hk : ∀ e m, IsHom p ⊤ m → IsHom p ⊤ fun q => m (κ e q) := fun e m hl =>
    ⟨((continuousOn_univ.1 hl.1).comp (con.comp (Continuous.prodMk_right e))).continuousOn, fun a _ b _ => by simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩
  replace p2 : ∀ i k, l k (x i) = (1 : Matrix (Ix g) (Ix g) ℤ_[p]) i k := p2
  replace p4 : ∀ m : Q → ℤ_[p], IsHom p ⊤ m → ∀ q, m q = ∑ k : Ix g, l k q * m (x k) := p4
  have p5 : ∀ (v : Ix g → ℤ_[p]) i, ∑ k : Ix g, l k (x i) * v k = v i := fun v i => by simp [p2, Matrix.one_apply, -Fintype.sum_sum_type]
  have p6 : ∀ v w, om p a b (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).1 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).1 = sy v w := fun v w => Finset.sum_congr rfl fun i _ => by
    rw [← p5 v (.inl i), ← p5 v (.inr i), ← p5 w (.inl i), ← p5 w (.inr i)]; rfl
  let H := (ProPGrothendieck.Ge F).comap π
  let ρ : H →* Matrix (Ix g) (Ix g) ℤ_[p] := ⟨⟨fun e => .of fun i k => l k (κ e.1⁻¹ (x i)), Matrix.ext fun i j => by simp [p2]⟩,
    fun a b => Matrix.ext fun i j => by simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using p4 _ (hk b.1⁻¹ _ (p1 j)) (κ a.1⁻¹ (x i))⟩
  have hρ : ∀ e i k, ρ e i k = l k (κ e.1⁻¹ (x i)) := fun _ _ _ => rfl
  have sp : ∀ e, symplecticAdjoint₂ (ρ e) * ρ e = 1 := fun e => preserves_symplecticForm_iff_adjoint_mul_eq_one.1 fun v w => by
    have := hH e.1⁻¹ _ (hκ _) _ _ (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).2 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).2
    rw [CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) 1 (π e.1⁻¹).toRingEquiv fun c => ((mem_Ge_iff_fixes_algebraic _ _).1 (inv_mem e.2 : e.1⁻¹ ∈ H) _ (mem_algebraicClosure_iff.1 c.2)).symm, map_one, Units.val_one, one_mul, p6] at this
    exact this
  have : CompactSpace H := isCompact_iff_compactSpace.1 ((isClosed_Ge F).preimage hπ).isCompact
  have hc : Continuous ρ := continuous_pi fun i => continuous_pi fun j => (continuousOn_univ.1 (p1 j).1).comp (con.comp (continuous_subtype_val.inv.prodMk continuous_const))
  refine ⟨fun ⟨m, m1, m2⟩ => ?_, fun ⟨n, hn⟩ => ⟨fun k => (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).1, fun k => ⟨(surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).2, fun i => (p2 i k).trans Matrix.one_apply⟩, fun f hf B hB =>
    symplecticGroup_mem_Zc_of_Cg (MonoidHom.mrange ρ) ⟨n, fun C c1 c2 => ?_⟩ B hB f (by rintro _ ⟨e, rfl⟩; exact hf e.1⁻¹ _ (inv_mem e.2 : e.1⁻¹ ∈ H) (hκ _))⟩⟩
  · have e : ∀ k q, (m k q).toAdd = l k q := fun k q => (p4 _ (isHom_toAdd_character (Y := Y) ⟨m k, (m1 k).1⟩) q).trans (by simp [hx, (m1 k).2, -Fintype.sum_sum_type])
    obtain ⟨n, hn⟩ := containsCongruenceSubgroup_of_zariskiDense (MonoidHom.mrange ρ) hp (zero_lt_two.trans_le hs.1) (isCompact_range hc).isClosed (by
      rintro _ ⟨e, rfl⟩
      exact ⟨sp e, e⁻¹, by rw [← one_mul (ρ e⁻¹), ← sp e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩) fun B hB f hf => m2 f (fun u c h1 h2 => by
      rw [kc u c h2]
      refine (congrArg (MvPolynomial.eval · f) (funext fun y => ?_)).trans (hf _ ⟨⟨u⁻¹, H.inv_mem h1⟩, rfl⟩)
      rw [e, RingHom.mapMatrix_apply, Matrix.map_apply, hρ, inv_inv]; rfl) B hB
    refine ⟨n, fun u v b1 b2 => ?_⟩
    obtain ⟨e, ha⟩ := hn (.of fun i k => l k (Sum.elim u v i)) (fun v w => (b1 _ _ (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).2 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).2).trans (p6 v w)) fun i j => by
      rw [Matrix.sub_apply, ← p2]
      have := b2 _ (surfaceCharacterOfAdditive (Y := Y) _ (p1 j)).2
      simp only [map_div, toAdd_div] at this
      rcases i with i | i
      exacts [(this i).1, (this i).2]
    have k : ∀ (t : Y.ContinuousPadicHom) i, t.1 (κ e.1⁻¹ (x i)) = t.1 (Sum.elim u v i) := fun t i =>
      (p4 _ (isHom_toAdd_character t) _).trans ((Finset.sum_congr rfl fun j _ => by rw [← hρ, ha]; rfl).trans (p4 _ (isHom_toAdd_character t) _).symm)
    exact ⟨e.1⁻¹, _, (inv_mem e.2 : e.1⁻¹ ∈ H), hκ _, fun t ht i => ⟨k ⟨t, ht⟩ (.inl i), k ⟨t, ht⟩ (.inr i)⟩⟩
  · have su : ∀ v : Ix g → ℤ_[p], ∃ q, ∀ k, l k q = v k := fun v => by
      let S : AddSubgroup (Ix g → ℤ_[p]) :=
        { carrier := Set.range fun q k => l k q
          zero_mem' := ⟨1, funext fun k => (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).1.map_one⟩
          add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, funext fun k => (p1 k).2 _ trivial _ trivial⟩
          neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, funext fun k => (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).1.map_inv a⟩ }
      have cl : IsClosed (S : Set (Ix g → ℤ_[p])) := (isCompact_range (continuous_pi fun k => continuousOn_univ.1 (p1 k).1)).isClosed
      have : ∑ i, v i • (1 : Matrix (Ix g) (Ix g) ℤ_[p]) i ∈ S := sum_mem fun i _ =>
        PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => s • (1 : Matrix (Ix g) (Ix g) ℤ_[p]) i ∈ S) (v i) (cl.preimage (by fun_prop)) fun n => by
          rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (show _ ∈ S from ⟨x i, funext (p2 i)⟩) n
      exact this.imp fun q h k => (congrFun h k).trans (by simp [Matrix.one_apply, -Fintype.sum_sum_type])
    choose u hu using fun i => su (C i)
    have ev : ∀ (t : Y.ContinuousPadicHom) i, (t.1 (u i)).toAdd = (C *ᵥ fun k => (t.1 (x k)).toAdd) i := fun t i => (p4 _ (isHom_toAdd_character t) _).trans (Finset.sum_congr rfl fun k _ => by rw [hu])
    have dv : ∀ (t : Y.ContinuousPadicHom) i, (p : ℤ_[p]) ^ n ∣ (t.1 (u i / x i)).toAdd := fun t i => by
      rw [show (t.1 (u i / x i)).toAdd = ((C - 1) *ᵥ fun k => (t.1 (x k)).toAdd) i by rw [map_div, toAdd_div, ev, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl]
      exact Finset.dvd_sum (s := Finset.univ) fun k _ => (c2 i k).mul_right (t.1 (x k)).toAdd
    obtain ⟨e, c, e1, e2, e3⟩ := hn (u ∘ .inl) (u ∘ .inr) (fun t t' ht ht' => (Finset.sum_congr rfl fun i _ => by
      rw [← ev ⟨t, ht⟩, ← ev ⟨t, ht⟩, ← ev ⟨t', ht'⟩, ← ev ⟨t', ht'⟩]; rfl).trans (c1 (fun k => (t (x k)).toAdd) fun k => (t' (x k)).toAdd))
      fun t ht i => ⟨dv ⟨t, ht⟩ (.inl i), dv ⟨t, ht⟩ (.inr i)⟩
    obtain rfl := kc e c e2
    refine ⟨⟨e⁻¹, (inv_mem e1 : e⁻¹ ∈ H)⟩, Matrix.ext fun i k => ?_⟩
    rw [hρ, inv_inv, ← hu]
    rcases i with i | i
    exacts [(e3 _ (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).2 i).1, (e3 _ (surfaceCharacterOfAdditive (Y := Y) _ (p1 k)).2 i).2]
theorem surfaceZariskiDensity_and_denseImageMembers : SurfaceActionLimitTower.ZariskiDenseImageCriterion ∧ SurfaceActionLimitTower.ZariskiDenseImageMembers := by
  refine ⟨fun p _ K _ hp hK => ?_, fun p _ r d hp hr hd H => (OpenSubgroupCriterionFirstCase.cyclotomicSecondHomologyMembers_holds p r d hp hr hd).2 ?_⟩
  · have : CharZero K := by
      obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
      exact f.charZero
    intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 h
    have i := zariskiDense_iff p K hp Ω Q E F A R g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 h
    exact ⟨i, fun z => OpenSubgroupCriterionFirstCase.oneFibre_or_openImage_with_members.1 p K hp hK Ω Q E F A R g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 (.inr ⟨h, i.1 z⟩)⟩
  · intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 e1 e2 _ h s
    exact H Ω Q E F A R g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 e1 e2 h ((zariskiDense_iff p _ hp Ω Q E F A R g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 h).2 s)
end ProPGrothendieck.SurfaceZariskiDensity
