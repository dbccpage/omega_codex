import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.UnpointedAtoms

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
open Setup
section
variable {X X' : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace X'] [Hadamard X'] [HCone X'] {K : Set X} {f : X → X'}
theorem isCone_image_of_isometry (h : IsoOn K f) (c : IsClosedUnderAddSmul K) : IsClosedUnderAddSmul (f '' K) :=
  ⟨⟨0, c.zero, h.zero c⟩, by rintro a _ ⟨x, hx, rfl⟩; exact ⟨_, c.smul a hx, h.smul a hx⟩,
    by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨_, c.box hx hy, h.box hx hy⟩⟩
theorem closed_image (h : IsoOn K f) (c : IsClosed K) : IsClosed (f '' K) := by
  have := c.completeSpace_coe
  rw [Set.image_eq_range]
  exact (Isometry.of_dist_eq (f := fun x : K => f x) fun a b => h.dist_eq a.2 b.2).isClosedEmbedding.isClosed_range
theorem exists_inv (h : IsoOn K f) (c : IsClosedUnderAddSmul K) : ∃ g : X' → X, (∀ x ∈ K, g (f x) = x) ∧ IsoOn (f '' K) g := by
  have : Nonempty X := ⟨0⟩
  have l : ∀ x ∈ K, Function.invFunOn f K (f x) = x := fun x hx => Set.InjOn.leftInvOn_invFunOn
    (fun a ha b hb e => dist_eq_zero.1 (by rw [← h.dist_eq ha hb, e, dist_self])) hx
  refine ⟨_, l, ?_, ?_⟩
  · rintro a _ ⟨x, hx, rfl⟩
    rw [← h.smul a hx, l _ hx, l _ (c.smul a hx)]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← h.box hx hy, l _ hx, l _ hy, l _ (c.box hx hy), h.dist_eq hx hy]
    exact ⟨rfl, rfl⟩
def famPull {Sel : Type} {Y : Type 1} [MetricSpace Y] [Hadamard Y] [HCone Y] (φ : FamSys Sel K Y) {K' : Set X'} {g : X' → X}
    (c : IsClosedUnderAddSmul K') (h : IsoOn K' g) (m : ∀ x ∈ K', g x ∈ K) : FamSys Sel K' Y where
  In y := (∀ p, y p ∈ K') ∧ φ.In fun p => g (y p)
  fam y := φ.fam fun p => g (y p)
  const x hx := ⟨fun _ => hx, φ.const _ (m x hx)⟩
  mem y hy := hy.1
  box y z hy hz := by
    simp only [fun p => h.box (hy.1 p) (hz.1 p)]
    exact ⟨⟨fun p => c.box (hy.1 p) (hz.1 p), (φ.box _ _ hy.2 hz.2).1⟩, (φ.box _ _ hy.2 hz.2).2⟩
  smul a y hy := by
    simp only [fun p => h.smul a (hy.1 p)]
    exact ⟨⟨fun p => c.smul a (hy.1 p), (φ.smul _ _ hy.2).1⟩, (φ.smul _ _ hy.2).2⟩
  dist_le y z _ hy hz e := φ.dist_le _ _ _ hy.2 hz.2 fun p => (h.dist_eq (hy.1 p) (hz.1 p)).trans_le (e p)
  le_dist y z _ hy hz e := φ.le_dist _ _ _ hy.2 hz.2 fun p => (e p).trans_eq (h.dist_eq (hy.1 p) (hz.1 p)).symm
  ip_eq y z _ hy hz e := φ.ip_eq _ _ _ hy.2 hz.2 fun p => (h.cone_inner_map_map_of_mem c (hy.1 p) (hz.1 p)).trans (e p)
def lookPull {A : Arith} {R : Reg} {W : LimitConeOverField A R.tower} {V : R.tower.Sight} {io mv} (L : Look W V K io mv) {K' : Set X'}
    {g : X' → X} (c : IsClosedUnderAddSmul K') (h : IsoOn K' g) (m : ∀ x ∈ K', g x ∈ K)
    {mv' : (∀ j, R.G j) → (∀ j, Matrix (R.σ j) (R.σ j) ℤ) → X' → X'} (e : ∀ k t, (∀ j, IsUnit (t j)) →
      Reg.IsInvertibleOfBoundedSize (P := fun _ => Unit) (fun j _ => t j) → ∀ x ∈ K', mv' k t x ∈ K' ∧ g (mv' k t x) = mv k t (g x)) :
    Look W V K' (fun x => io (g x)) mv' where
  Y := L.Y
  red := L.red
  red_lip := L.red_lip
  red_nrm := L.red_nrm
  red_iso := L.red_iso
  φ := famPull L.φ c h m
  reduce_inclusion x hx := L.reduce_inclusion _ (m x hx)
  act := L.act
  act_iso := L.act_iso
  act_mul := L.act_mul
  off_red := L.off_red
  act_fam k t y s hy := by
    have e' := fun p => e (fun j => k j (p j)) (fun j => (t j).1) (fun j => (t j).isUnit)
      (s.imp fun _ a => a.mono fun _ b _ => b true) _ (hy.1 p)
    obtain ⟨a, b⟩ := L.act_fam k t _ s hy.2
    exact ⟨⟨fun p => (e' p).1, a.congr fun p => (e' p).2.symm⟩, b.trans (L.φ.congr fun p => (e' p).2.symm)⟩
  span n k t ϱ ϱ' a θ y hy ad tt s fx := L.span n k t ϱ ϱ' a θ _ hy.2 ad tt s fun p b hb => by
    rw [← (e _ (fun j => t j (b j)) (fun j => IsUnit.of_mul_eq_one (t j (-b j))
      (by rw [← (ad j _ _).2.1, add_neg_cancel, (ad j 0 0).2.2])) (s.imp fun _ a => a.mono fun j b _ => b ⟨_, hb j⟩) _ (hy.1 p)).2,
      fx p b hb]
end

variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Z : Zero A S.reg} {B : Bar Z}
theorem uniform_affineForm (p : UnpointedAtomParameter S) (m : ℕ → R → ℤ) (h : ∀ j, (p j).2 ⬝ᵥ m j = 1) (i) : Unif (af p i) :=
  unif_add fun c => ⟨(Equiv.addRight fun r => m i.1 r * c).prodCongr (Equiv.refl _), fun w => by
    have := congrArg (Int.cast : ℤ → ZMod i.2.1.1) (h i.1)
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_one] at this
    simp only [af, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.coe_refl, id, dotProduct, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, this, one_mul, add_assoc]⟩
theorem atom_law (hT : MonomialMatrixTauStatement) (h : BarLaws B) (r) (f : ∀ j, S.Ω j → ℤ) (hf : ∀ j ω, |f j ω| ≤ S.N j) :
    ptI B (atom r f) ∈ bar B '' Z.K ∧ ∀ k, ∀ g ∈ S.BoundedTranslationShearSubgroup,
      mvB B k (fun j => S.τ j (g j).1) (ptI B (atom r f)) = ptI B (pb k g (atom r f)) := by
  let p : UnpointedAtomParameter S := fun j => (-f j, Pi.single r 1)
  have c := isCone_image_of_isometry B.φ.isoOn Z.cn
  have e : atom r f = fun i => Setoid.ker (af p i) := funext fun i => congrArg _ (funext fun w => by
    simp [af, p, dotProduct, Pi.single_apply, neg_add_eq_sub])
  have t := tendsto_unpointed_atom h (uniform_affineForm p (fun _ => Pi.single r 1) fun _ => by simp [p])
  rw [← e] at t
  have m := sa_mem hT h r (f := fun j => -f j) fun j ω => by simpa using hf j ω
  refine ⟨(closed_image B.φ.isoOn Z.closed).mem_of_tendsto t (.of_forall fun n =>
    c.smul _ (c.boxSum fun a _ => c.box (m _ _) (m _ _))), fun k g hg => ?_⟩
  have i : Iso (mvB B k fun j => S.τ j (g j).1) := B.act_iso _ _ (isUnitAtPrimes_tau hT g)
  have t' := tendsto_unpointed_atom h (uniform_affineForm (fun j => (fun ω => (tf g p j).1 (ω.mv (k j).1), (tf g p j).2))
    (fun j => (g j)⁻¹.1.a *ᵥ Pi.single r 1) fun j => by
      simp only [tf, p]
      rw [← dotProduct_mulVec, mulVec_mulVec, ← Aff.mul_a, Units.mul_inv]
      simp)
  refine (tendsto_nhds_unique ((i.1.continuous.tendsto _).comp t) (t'.congr fun n => ?_)).trans
    (congrArg _ (funext fun i => congrArg Setoid.ker (funext fun w => ?_)))
  · simp only [Function.comp, unpointedAtomPoint, i.smul, i.boxSum, i.box, move hT h k hg]
    rfl
  · change _ = (Aff.map (Int.castRingHom _) (g i.1).1).app w.1 (w.2.ξ _) r - (f i.1 (w.2.mv (k i.1).1) : ZMod i.2.1.1)
    simp only [af, tf, p, single_dotProduct, single_vecMul]
    simp [Aff.app, Aff.map, mulVec, dotProduct, ResiduesAndBoxes.ξ, ResiduesAndBoxes.mv]
    ring
theorem party_partitionPoint_mem_and_equivariant (hT : MonomialMatrixTauStatement) (h : BarLaws B) (y : ∀ j, Setoid (S.Ω j)) (s : Sml (partitionVariable y)) :
    ptI B (partitionVariable y) ∈ bar B '' Z.K ∧ ∀ k (g : S.IntegralAffineSequences),
      mvB B k (fun j => S.τ j (g j).1) (ptI B (partitionVariable y)) = ptI B (pb k g (partitionVariable y)) := by
  classical
  have s' : SmB fun i => (y i.1).comap Prod.fst := fewClasses_comap s
  refine ⟨?_, fun k g => ?_⟩
  · obtain ⟨C, hC⟩ := s
    have ev : ∀ᶠ j in (S.U : Filter ℕ), Det (S.P₀ j ^ ⌈C⌉₊) ⊤ ((y j).comap (Prod.fst : S.Hat j → _)) :=
      (eventually_comap.1 hC).mono fun j a => by
        obtain ⟨P, hP⟩ := S.Pm_ne j
        obtain ⟨m, b, d⟩ := a ⟨j, P, hP⟩ rfl
        refine ((det_comap d fun ω : S.Hat j => (0, ω.1)).mono_left fun _ _ _ => trivial).mono ?_
        have l := one_le_logScale₂ (S := S) j
        have p : (0 : ℝ) < S.P₀ j := by exact_mod_cast (by have := S.P₀_ge j; omega)
        have := (Real.le_exp_log m).trans (Real.exp_le_exp.2 (b.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by linarith))))
        change _ ≤ Real.exp (_ * Real.log (S.P₀ j)) at this
        rw [← Real.log_pow, Real.exp_log (by positivity)] at this
        exact_mod_cast this
    obtain ⟨x, hx, e⟩ := h.red (fun j _ => if Det (S.P₀ j ^ ⌈C⌉₊) ⊤ ((y j).comap (Prod.fst : S.Hat j → _)) then (y j).comap Prod.fst else ⊤)
      ⟨⌈C⌉₊, fun j _ => by
        split_ifs with a
        exacts [a, (Det.of_le le_rfl).mono (Nat.one_le_pow _ _ (by have := S.P₀_ge j; omega))]⟩
    refine ⟨x, hx, e.trans (h.sys.det _ _ (fun _ => 1) s' (to_nine _) (((fst_most S.reg).eventually ev).mono fun i a => ?_)).symm⟩
    rw [if_pos a]
    exact ⟨.of_le le_rfl, .of_le le_rfl⟩
  · rw [mvB, (act_split _ (isUnitAtPrimes_tau hT g) _).1, π_inv]
    exact (congrArg _ (h.const _ (fun j => (y j).comap Prod.fst) (isUnitAtPrimes_tau hT g) s')).trans
      (h.ren (fun j _ => (ResiduesAndBoxes.perm _ (k j)).symm) _ s')
def plain (hT : MonomialMatrixTauStatement) (h : BarLaws B) : Plain S where
  Y := B.Y
  pt := ptI B
  sys := pointSystem_of_laws_at_primes h
  K := bar B '' Z.K
  closed := closed_image B.φ.isoOn Z.closed
  cn := isCone_image_of_isometry B.φ.isoOn Z.cn
  mv := mvB B
  mv_iso _ g := B.act_iso _ _ (isUnitAtPrimes_tau hT g)
  atom := atom_law hT h
  party := party_partitionPoint_mem_and_equivariant hT h
end At

open At in
theorem atom_system_of_laws_at_primes (hT : MonomialMatrixTauStatement) (hG : GroundStatement) (hB : ValueAlongCurveStatement) : LatticeSettingStatement := by
  intro A dg R Kd _ _ _ P₀ T a b c
  obtain ⟨d, hd, H⟩ := hB A R Kd P₀ T a b c
  refine ⟨d, hd, fun S e₁ e₂ e₃ => ?_⟩
  obtain ⟨Z, B, W, io, i₁, i₂, lk⟩ := hG A dg S.reg
  obtain ⟨g, l, ig⟩ := exists_inv (f := bar B) B.φ.isoOn Z.cn
  have m : ∀ x ∈ bar B '' Z.K, g x ∈ Z.K := by rintro _ ⟨x, hx, rfl⟩; rwa [l x hx]
  refine ⟨⟨plain hT (H S e₁ e₂ e₃ Z B), W, fun x => io (g x), ⟨fun c x hx => ?_, fun x hx y hy => ⟨?_, ?_⟩⟩,
    fun x hx => i₂ _ (m x hx), fun V hV => ?_⟩⟩
  · exact (congrArg io (ig.smul c hx)).trans (i₁.smul c (m x hx))
  · exact (i₁.dist_eq (m x hx) (m y hy)).trans (ig.dist_eq hx hy)
  · exact (congrArg io (ig.box hx hy)).trans (i₁.box (m x hx) (m y hy))
  · obtain ⟨L⟩ := lk V hV
    refine ⟨lookPull L (isCone_image_of_isometry (f := bar B) B.φ.isoOn Z.cn) ig m (mv' := mvB B) ?_⟩
    rintro k t u s _ ⟨x, hx, rfl⟩
    have m' := (Z.mv_mem (fun j => S.reg.π j (k j)⁻¹) t s x).2 hx
    rw [mvB, ← bar_mv _ u hx m', l _ m', l _ hx]
    exact ⟨⟨_, m', rfl⟩, rfl⟩

end HeightLimitLattices
