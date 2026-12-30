import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Main

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C
variable {p : ℕ} [hp : Fact p.Prime] {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] {R V W : Subgroup Φ}
section
variable {M : Type} [AddCommGroup M] [TopologicalSpace M]
theorem u2_z [T1Space M] {r : Φ} (e : (Subgroup.normalClosure {r}).topologicalClosure = R) (n : R.Normal) (c : IsClosed (R : Set Φ)) (m : r ∈ R) {η : Φ → M} (h : Inv R ⊤ η) (z : η r = 0) : ∀ y ∈ R, η y = 0 := by
  let K : Subgroup Φ := ⟨⟨⟨{y | y ∈ R ∧ η y = 0}, fun a b => ⟨mul_mem a.1 b.1, by rw [h.1.2 _ a.1 _ b.1, a.2, b.2, add_zero]⟩⟩, one_mem R, continuousHomOn_apply_one h.1⟩, fun a => ⟨inv_mem a.1, by rw [continuousHomOn_apply_inv h.1 a.1, a.2, neg_zero]⟩⟩
  have : K.Normal := ⟨fun y a g => ⟨n.conj_mem _ a.1 g, (h.2 g trivial y a.1).trans a.2⟩⟩
  exact fun y o => ((Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (N := K) (by rintro _ rfl; exact ⟨m, z⟩)) (h.1.1.preimage_isClosed_of_isClosed c isClosed_singleton)) (e.ge o)).2
omit [IsTopologicalGroup Φ] in
theorem u2_hi {χ : Φ → M} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V χ) (l : R ≤ V) : Inv R V χ := ⟨⟨h.1.mono l, fun y a z b => h.2 y (l a) z (l b)⟩, fun _ a _ b => hom_conj_eq_of_mem h a (l b)⟩
theorem u2_t [CompactSpace Φ] [ContinuousAdd M] (n : W.Normal) (o : IsOpen (W : Set Φ)) (l : W ≤ V) {m : Φ → M} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn W m) : ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V χ ∧ ∀ z ∈ W, χ z = cor V W m z :=
  have := finite_quotient_subgroupOf_of_isOpen V W o
  ⟨_, transfer_hom_of_isOpen W V o h, fun _ a => transfer_eq_corestriction W V l m a⟩
omit [TopologicalSpace Φ] [IsTopologicalGroup Φ] [TopologicalSpace M] in
theorem u2_c0 (n : R.Normal) {m : Φ → M} (h : ∀ r ∈ R, m r = 0) {r} (a : r ∈ R) : cor V W m r = 0 := (corestriction_congr V W (β' := fun _ => 0) fun v _ => h _ (inv_mul_mul_mem_of_normal n a v)).trans finsum_zero
variable [CompactSpace Φ] [ContinuousAdd M] {U : ℕ → Subgroup Φ} (T : IsCofinalOpenNormalTower R U) {β : ℕ → Φ → M} (f : Fam R U β)
include T f
theorem u2_dn (i j : ℕ) (h : Ext R (U (i + j)) (β (i + j))) : Ext R (U i) (β i) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨χ, a, b⟩ := h
    obtain ⟨χ', a', b'⟩ := u2_t (T.2.2.2.1 (i + j + 1)).1 (T.2.2.2.1 (i + j + 1)).2.1 (T.2.2.2.1 (i + j)).2.2.1 a
    exact ih ⟨χ', a', fun r m => (b' r ((T.2.2.2.1 _).2.2.2 m)).trans ((corestriction_congr _ _ fun v _ => b _ (inv_mul_mul_mem_of_normal T.1 m v)).trans (f.2 _ r m).symm)⟩
end
variable [CompactSpace Φ]
theorem form_eq_of_eq_on_inter (n : W.Normal) (o : IsOpen (W : Set Φ)) {a b : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V a) (h' : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V b) (e : ∀ z ∈ W, z ∈ V → a z = b z) : ∀ y ∈ V, a y = b y := fun y m => by
  have := W.quotient_finite_of_isOpen o
  have k {a : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V a) (j : ℕ) : a (y ^ j) = j * a y := j.rec (by simpa using continuousHomOn_apply_one h) fun j q => by rw [pow_succ, h.2 _ (pow_mem m j) _ m, q]; push_cast; ring
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 W.index_ne_zero_of_finite) ((k h _).symm.trans ((e _ (W.pow_index_mem y) (pow_mem m _)).trans (k h' _)))
variable [T2Space Φ] [TotallyDisconnectedSpace Φ] {U : ℕ → Subgroup Φ} (T : IsCofinalOpenNormalTower R U)
include T
theorem u2_on {β₀ : Φ → ZMod p} {j} (O : One p R (U j) β₀) (i : Inv R (U j) β₀) (n : ¬ Ext R (U j) β₀) : (∃ s, ∀ η : Φ → ℤ_[p], Inv R (U j) η → η s = 0 → Ext R (U j) η) ∧
    ∀ l : Φ → ℤ_[p], AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) l → (∀ k ≥ j, ∃ k' ≥ k, ∃ m, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k') m ∧ (∀ r ∈ R, m r = 0) ∧ ∀ z ∈ U k', l z = cor (U j) (U k') m z) → ∀ y ∈ U j, ∃ z, l y = p * z := by
  obtain ⟨Φ', _, _, _, _, _, _, d, x, θ, r, hP, hx, c, hB, on, mr, nr, cl, lv⟩ := O
  have lR := fun i => (T.2.2.2.1 i).2.2.2
  have nR := T.1.comap θ
  have cR : IsClosed (R.comap θ : Set Φ') := T.2.1.preimage c
  have pl {M : Type} [AddCommGroup M] [TopologicalSpace M] {η : Φ → M} (h : Inv R (U j) η) : Inv (R.comap θ) ⊤ fun z => η (θ z) :=
    ⟨⟨h.1.1.comp c.continuousOn fun _ => id, fun y a z b => by simp only [map_mul, h.1.2 _ a _ b]⟩, fun u _ y a => by simp only [map_mul, map_inv, h.2 _ (hB u) _ a]⟩
  refine ⟨⟨θ r, fun η h z => as_h2 Φ Φ' _ R _ θ η T.1 T.2.1 (lR j) c hB on h ⟨0, ⟨continuousOn_const, by simp⟩, fun y m => (u2_z cl nR cR mr (pl h) z y m).symm⟩⟩, fun l hl H => ?_⟩
  have mn (χ : Φ' → ZMod p) (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ⊤ χ) : ∀ y ∈ R.comap θ, χ y = 0 := u2_z cl nR cR mr (u2_hi h le_top) (by_contra fun o => n (as_h2 Φ Φ' _ R _ θ _ T.1 T.2.1 (lR j) c hB on i
    ⟨fun z => β₀ (θ r) / χ r * χ z, ⟨continuousOn_const.mul h.1, fun y a z b => by simp only [h.2 y a z b, mul_add]⟩, fun y m => (sub_eq_zero.1
      (u2_z cl nR cR mr (cl_inv_sub (cl_inv_mul p _ (u2_hi h le_top)) (pl i)) (by simp [o]) y m))⟩))
  obtain ⟨e, e', h1, h2⟩ := freeSystemCharactersExist_holds p Φ' d x hP hx
  have he i : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ⊤ (e i) := ⟨(h1 i).1.continuous.continuousOn, fun y _ z _ => (h1 i).2.1 y z⟩
  have dt := (finiteLevelPoincareDuality_holds₂ p Φ' d x _ _ e e' hP hx nR cR h1 (fun i => mn _ (he i)) h2 lv r mr nr).2
  have red {G : Type} [Group G] [TopologicalSpace G] {V : Subgroup G} {f : G → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V f) : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V fun y => PadicInt.toZMod (f y) :=
    ⟨(continuous_padicInt_toZMod p).comp_continuousOn h.1, fun y a z b => by simp only [h.2 y a z b, map_add]⟩
  have ph {k} {m : Φ → ℤ_[p]} (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U k) m) : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ((U k).comap θ) fun z => m (θ z) := ⟨h.1.comp c.continuousOn fun _ => id, fun y a z b => by simp only [map_mul, h.2 _ a _ b]⟩
  have hl' : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn ⊤ fun z => l (θ z) := ⟨hl.1.comp c.continuousOn fun y _ => hB y, fun y _ z _ => by simp only [map_mul, hl.2 _ (hB y) _ (hB z)]⟩
  have : NeZero p := ⟨hp.1.ne_zero⟩
  have ex := hom_zmod_eq_of_eq_on_freeSys p ⊤ hx p ⟨1, (pow_one p).symm⟩ (red hl') (φ' := fun y => ∑ i, PadicInt.toZMod (l (θ (x i))) * e i y) ⟨continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (he i).1,
    fun y _ z _ => by simp only [(h1 _).2.1, mul_add, Finset.sum_add_distrib]⟩ fun m => by simp [(h1 _).2.2]
  have z0 : (fun i => PadicInt.toZMod (l (θ (x i)))) = 0 := Matrix.eq_zero_of_mulVec_eq_zero dt.ne_zero (funext fun a => by
    let K : Subgroup Φ' := (MonoidHom.mk' (fun y => Multiplicative.ofAdd (e a y)) (h1 a).2.1).ker
    obtain ⟨k, jk, lk⟩ := on_cof R U T θ c K ((h1 a).1.isOpen_fiber 0) (mn _ (he a)) j
    obtain ⟨k, kk, m, hm, m0, em⟩ := H k jk
    replace lk := (Subgroup.comap_mono (antitone_nat_of_succ_le (fun i => (T.2.2.2.1 i).2.2.1) kk)).trans lk
    have nk := (T.2.2.2.1 k).1.comap θ
    have ok : IsOpen ((U k).comap θ : Set Φ') := (T.2.2.2.1 k).2.1.preimage c
    have := Subgroup.quotient_finite_of_isOpen _ ok
    have := Fintype.ofFinite (Φ' ⧸ (U k).comap θ)
    have := QuotientGroup.discreteTopology ok
    have ct (t) : Continuous fun g => m (θ (transversalCocycle₂ ((U k).comap θ) g t)) := (ph hm).1.comp_continuous ((continuous_const.mul continuous_id).mul
      ((continuous_of_discreteTopology (f := fun q : Φ' ⧸ (U k).comap θ => (q⁻¹ * t).out)).comp QuotientGroup.continuous_mk)) fun g => transversalCocycle_mem _ g t
    have ad g h t : m (θ (transversalCocycle₂ ((U k).comap θ) (g * h) t)) = _ := (congrArg (fun z => m (θ z)) (transversalCocycle_mul _ g h t)).trans ((ph hm).2 _ (transversalCocycle_mem _ _ _) _ (transversalCocycle_mem _ _ _))
    have tr := form_eq_of_eq_on_inter nk ok hl' (b := fun g => ∑ t, m (θ (transversalCocycle₂ ((U k).comap θ) g t))) ⟨(continuous_finsetSum _ fun t _ => ct t).continuousOn, fun g _ h _ => by
      simp only [ad, Finset.sum_add_distrib]
      exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft (g : Φ' ⧸ (U k).comap θ)⁻¹) fun t => m (θ (transversalCocycle₂ _ h t)))⟩ fun z u _ => by
        simp only [transversalCocycle_of_mem _ u]
        rw [em _ u, on_cor_pull (T.2.2.2.1 k).1 le_rfl θ hB (fun y o => (on y o).imp fun _ => (lR k ·)) (u2_hi hm le_rfl).2 u, finsum_eq_sum_of_fintype]
    have eo (g : Φ') (t : Φ' ⧸ (U k).comap θ) : e a ((g : Φ' ⧸ _) * t).out = e a g + e a t.out := by
      rw [← (h1 a).2.1, ← mul_inv_cancel_left (g * t.out) ((g : Φ' ⧸ (U k).comap θ) * t).out, (h1 a).2.1, show e a _ = 0 from lk (QuotientGroup.eq.1 (by simp)), add_zero]
    have := mn (fun g => ∑ t, PadicInt.toZMod (m (θ (transversalCocycle₂ ((U k).comap θ) g t))) * e a t.out - ∑ i, e' a i g * PadicInt.toZMod (l (θ (x i)))) ⟨((continuous_finsetSum _ fun t _ =>
      ((continuous_padicInt_toZMod p).comp (ct t)).mul continuous_const).sub (continuous_finsetSum _ fun i _ => (h2 a i).1.continuous.mul continuous_const)).continuousOn, fun g _ h _ => by
        have q := Equiv.sum_comp (Equiv.mulLeft (g : Φ' ⧸ (U k).comap θ)) fun t => PadicInt.toZMod (m (θ (transversalCocycle₂ _ h ((g : Φ' ⧸ _)⁻¹ * t)))) * e a t.out
        have w := (ex h trivial).symm.trans (congrArg PadicInt.toZMod (tr h trivial))
        simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, eo, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, map_sum] at q w
        simp only [ad, map_add, add_mul, Finset.sum_add_distrib, (h2 a _).2.1, ← q, ← w, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun i _ => show e a g * e i h * PadicInt.toZMod (l (θ (x i))) = PadicInt.toZMod (l (θ (x i))) * e i h * e a g by ring]
        ring⟩ r mr
    rw [Finset.sum_eq_zero fun t _ => by rw [transversalCocycle_of_mem ((U k).comap θ) (lR k mr), m0 _ (inv_mul_mul_mem_of_normal nR mr _), map_zero, zero_mul], zero_sub, neg_eq_zero] at this
    exact this)
  intro y my
  obtain ⟨z, mz⟩ := on y my
  obtain ⟨k, -, m, -, m0, em⟩ := H j le_rfl
  refine exists_eq_prime_mul_of_toZMod_eq_zero p ?_
  rw [← inv_mul_cancel_right y (θ z), hl.2 _ (lR j mz) _ (hB z), em _ (lR k mz), u2_c0 T.1 m0 mz, zero_add, ex z trivial]
  simp [show ∀ i, PadicInt.toZMod (l (θ (x i))) = 0 from congrFun z0]
omit hp [T2Space Φ] [TotallyDisconnectedSpace Φ] in
theorem u2_fs {M : Type} [AddCommGroup M] [TopologicalSpace M] [ContinuousSub M] {β γ : ℕ → Φ → M} (a : Fam R U β) (b : Fam R U γ) : Fam R U fun i r => β i r - γ i r :=
  ⟨fun i => cl_inv_sub (a.1 i) (b.1 i), fun i r m => have := finite_quotient_subgroupOf_of_isOpen (U i) _ (T.2.2.2.1 (i + 1)).2.1; by rw [corestriction_sub, ← a.2 i r m, ← b.2 i r m]⟩
variable (hP : ProP p Φ) (hF : IsFreeProP p (⊤ : Subgroup Φ))
include hP hF
omit T in
theorem u2_cl (o : IsOpen (V : Set Φ)) (l : R ≤ V) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {β : X → Φ → ℤ_[p]} (c : ∀ r, Continuous (β · r)) (a : ℤ_[p]) :
    IsClosed {x | ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V χ ∧ ∀ r ∈ R, ∃ z, β x r - χ r = a * z} ∧ ∀ x, (∀ n : ℕ, ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V χ ∧ ∀ r ∈ R, ∃ z, β x r - χ r = p ^ n * z) → Ext R V (β x) := by
  obtain ⟨n, g, hg⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF V o
  obtain ⟨E, e1, -, e3, e4⟩ := exists_coordinates_hom_of_freeSys p V o hg
  have cl (a : ℤ_[p]) : IsClosed {z : X × (Fin n → ℤ_[p]) | ∀ r ∈ R, ∃ w, β z.1 r - E z.2 r = a * w} := by
    simp only [Set.ofPred_forall, eq_comm (b := a * _)]
    exact isClosed_iInter fun r => isClosed_iInter fun _ => (isCompact_range (continuous_const_mul a)).isClosed.preimage (((c r).comp continuous_fst).sub ((e3 r).comp continuous_snd))
  have tr {a x} : (∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V χ ∧ ∀ r ∈ R, ∃ z, β x r - χ r = a * z) → ∃ k, ∀ r ∈ R, ∃ z, β x r - E k r = a * z := fun ⟨χ, u, v⟩ => ⟨_, fun r m => e4 χ u r (l m) ▸ v r m⟩
  refine ⟨?_, fun x h => ?_⟩
  · convert ((cl a).isCompact.image continuous_fst).isClosed using 1
    exact Set.ext fun x => ⟨fun h => (tr h).elim fun k u => ⟨(x, k), u, rfl⟩, by rintro ⟨z, u, rfl⟩; exact ⟨_, e1 _, u⟩⟩
  obtain ⟨k, hk⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n : ℕ => {k | ∀ r ∈ R, ∃ z, β x r - E k r = p ^ n * z})
    (fun n k u r m => (u r m).elim fun z w => ⟨p * z, by rw [w]; ring⟩) (fun n => tr (h n)) ((cl _).preimage (.prodMk_right x)).isCompact fun n => (cl _).preimage (.prodMk_right x)
  exact ⟨_, e1 k, fun r m => (sub_eq_zero.1 (padicInt_eq_zero_of_forall_pow_dvd₅ fun j => Set.mem_iInter.1 hk j r m)).symm⟩
theorem exists_fixed_family_mod_p_not_extend {β : ℕ → Φ → ℤ_[p]} (f : Fam R U β) (x : Fix R U β) (n : ¬ ∀ i, Ext R (U i) (β i)) : ∃ b : ℕ → Φ → ZMod p, Fam R U b ∧ Fix R U b ∧ ∃ i, ¬ Ext R (U i) (b i) := by
  have t := T.2.2.2.1
  have hFr := fun i => AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF (U i) (t i).2.1
  obtain ⟨e, h1, h2⟩ : ∃ a : ℕ, (∀ j, ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) χ ∧ ∀ r ∈ R, ∃ z, β j r - χ r = p ^ a * z) ∧ ¬ ∀ j, ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) χ ∧ ∀ r ∈ R, ∃ z, β j r - χ r = p ^ (a + 1) * z := by_contra fun o =>
    n fun i => (u2_cl hP hF (t i).2.1 (t i).2.2.2 (β := fun _ : Unit => β i) (fun _ => continuous_const) 0).2 () fun a => a.rec (motive := fun a => ∀ j, ∃ χ, AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (U j) χ ∧ ∀ r ∈ R, ∃ z, β j r - χ r = p ^ a * z)
      (fun j => ⟨0, ⟨continuousOn_const, by simp⟩, by simp⟩) (fun a q => by_contra fun w => o ⟨a, q, w⟩) i
  obtain ⟨ch, hc⟩ := exists_compatible_homs_mod p R U β T hFr f _ h1
  have g := u2_fs T f ⟨fun i => u2_hi (hc i).1 (t i).2.2.2, fun i => (hc i).2.2⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Φ → ℤ_[p], B = fun i r => padicIntDivPrimePow p e (β i r - ch i r) := ⟨_, rfl⟩
  have b i r (m : r ∈ R) : (p : ℤ_[p]) ^ e * B i r = β i r - ch i r := hB ▸ prime_pow_mul_divPrimePow p ((hc i).2.1 r m)
  have ne := padicInt_prime_pow_ne_zero p e
  have fi i := finite_quotient_subgroupOf_of_isOpen (U i) _ (t (i + 1)).2.1
  have gB : Fam R U B := ⟨fun i => ⟨⟨hB ▸ continuousOn_divPrimePow p (g.1 i).1.1 (hc i).2.1, fun y u z v => mul_left_cancel₀ ne (by rw [mul_add, b _ _ u, b _ _ v, b _ _ (mul_mem u v)]; exact (g.1 i).1.2 y u z v)⟩,
    fun y u z v => mul_left_cancel₀ ne (by rw [b _ _ v, b _ _ (T.1.conj_mem z v y)]; exact (g.1 i).2 y u z v)⟩, fun i r m => mul_left_cancel₀ ne (by
      rw [b _ _ m]
      exact (g.2 i r m).trans ((corestriction_congr _ _ fun v _ => (b _ _ (inv_mul_mul_mem_of_normal T.1 m v)).symm).trans (corestriction_map _ _ (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ e)) (B (i + 1)) r)))⟩
  have zc := continuous_padicInt_toZMod p
  refine ⟨fun i r => PadicInt.toZMod (B i r), ⟨fun i => ⟨⟨zc.comp_continuousOn (gB.1 i).1.1, fun y u z v => by simp only [(gB.1 i).1.2 y u z v, map_add]⟩, fun y u z v => congrArg _ ((gB.1 i).2 y u z v)⟩,
    fun i r m => (congrArg _ (gB.2 i r m)).trans (corestriction_map _ _ (PadicInt.toZMod (p := p)).toAddMonoidHom _ r).symm⟩, fun i y => ?_, by_contra fun o => h2 fun j => ?_⟩
  · have := T.1
    have := fun i => (t i).1
    obtain ⟨η, u, v⟩ := family_extends_of_prime_pow_mul_extends p R U hP hF T e _ (u2_fs T (β := fun j r => B j (y * r * y⁻¹)) ⟨fun j => cl_inv_conj T.1 (fun z m => (t j).1.conj_mem z m y) (gB.1 j),
      fun j r m => (gB.2 j _ (T.1.conj_mem r m y)).trans (corestriction_conj R _ _ (gB.1 _).2 y m).symm⟩ gB) (fun j => by
        have q : Ext R (U j) (ch j) := ⟨_, (hc j).1, fun _ _ => rfl⟩
        obtain ⟨χ, u, v⟩ := cl_ext_add (x j y) (cl_ext_add (cl_ext_neg (cl_ext_conj T.1 (fun z m => (t j).1.conj_mem z m y) q)) q)
        exact ⟨χ, u, fun r m => by simp only [v r m, mul_sub, b _ _ m, b _ _ (T.1.conj_mem r m y)]; ring⟩) i
    exact ⟨fun z => PadicInt.toZMod (η z), ⟨zc.comp_continuousOn u.1, fun y a z b => by simp only [u.2 y a z b, map_add]⟩, fun r m => by simp only [v r m, map_sub]⟩
  obtain ⟨η, u, v⟩ := not_not.1 (not_exists.1 o j)
  obtain ⟨_, a, ha⟩ := hFr j
  obtain ⟨l, u', v'⟩ := exists_padicInt_lift_hom_of_freeSys p (U j) (t j).2.1 ha η u
  refine ⟨fun z => ch j z + p ^ e * l z, ⟨(hc j).1.1.add (continuousOn_const.mul u'.1), fun y a z b => by simp only [(hc j).1.2 y a z b, u'.2 y a z b]; ring⟩, fun r m => ?_⟩
  obtain ⟨w, q⟩ := exists_eq_prime_mul_of_toZMod_eq_zero p (v := B j r - l r) (by rw [map_sub, v' r ((t j).2.2.2 m), v r m, sub_self])
  exact ⟨w, by linear_combination (p : ℤ_[p]) ^ e * q - b j r m⟩
end ProPGrothendieck.SO.U
