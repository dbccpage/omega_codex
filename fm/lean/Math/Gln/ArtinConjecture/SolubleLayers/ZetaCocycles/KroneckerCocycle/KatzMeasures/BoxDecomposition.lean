import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.RiemannSums
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
noncomputable section
open Matrix NumberField Filter Topology Set
namespace ArtinSoluble.Z.K.Katz
open Ad (val ev)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {P : Set (Pl k)} {n : Type} [Fintype n] [DecidableEq n]
  {Z : Set (n → Af k)} {x : n → Af k} {m : ℕ}

theorem dense_units (b : (Af k)ˣ) : DenseRange fun a : kˣ => b.1 * algebraMap k _ a.1 := by
  refine b.mulLeft.surjective.denseRange.comp (f := fun a : kˣ => algebraMap k (Af k) a.1) (Dense.of_closure (Dense.mono ?_ denseRange_algebraMap))
    (continuous_const.mul continuous_id)
  rintro _ ⟨a, rfl⟩
  obtain rfl | h := eq_or_ne a 0
  · rw [_root_.map_zero]
    exact mem_closure_of_tendsto Ad.tendsto_factorial (.of_forall fun j => ⟨.mk0 _ (Nat.cast_ne_zero.2 j.factorial_ne_zero), map_natCast (algebraMap k (Af k)) _⟩)
  · exact subset_closure ⟨.mk0 a h, rfl⟩

theorem isIntegral_iff_algebraMap_mem_ints {a : k} : IsIntegral ℤ a ↔ algebraMap k _ a ∈ Ad.integralFiniteAdeles₈ k :=
  ⟨fun h => Ad.alg_mem ⟨a, h⟩, fun h => (Ad.of_alg_mem h).elim fun b e => e ▸ b.2⟩

theorem mem_disc_iff_idem_mul_mem_ints {a : k} : a ∈ WeilPairingLegendre.disc X ↔ idem X.connᶜ * algebraMap k _ a ∈ Ad.integralFiniteAdeles₈ k := by
  rw [idem_mul_mem]
  refine forall₂_congr fun w _ => ⟨fun ⟨r, n, h⟩ => ?_, fun h => (Ad.away (x := fun _ : Unit => _) fun _ => h).imp fun r h =>
    ⟨h.1, (WeilPairingLegendre.mem_std X).2 (fun _ => show IsIntegral ℤ (r * a : k) by rw [isIntegral_iff_algebraMap_mem_ints, _root_.map_mul]; exact h.2 ())⟩⟩
  have := (isIntegral_iff_algebraMap_mem_ints (a := r * a)).1 ((WeilPairingLegendre.mem_std X).1 h ()) w
  rw [Ad.val_alg] at this ⊢
  rw [_root_.map_mul] at this
  exact (le_mul_of_one_le_left' (not_lt.1 (mt (w.valuation_lt_one_iff_mem (K := k) _).1 n))).trans this

theorem fin_eq (h : X.IsFin Z) : IsOpen Z ∧ ∃ K, IsCompact K ∧ Z = (idem X.connᶜ • ·) ⁻¹' K := by
  obtain ⟨K, c, o, rfl⟩ := h
  refine ⟨isOpen_iff_mem_nhds.2 fun x ⟨z, a, b⟩ => mem_of_superset ((o.preimage (continuous_sub_right (x - z))).mem_nhds (by simpa))
    fun y h => ⟨_, h, by simpa⟩, _, c.image (continuous_const_smul (idem X.connᶜ)), Set.ext fun x => exists_congr fun z => and_congr_right' ?_⟩
  refine ⟨fun h => funext fun i => Ad.ev_ext fun w => ?_, fun h i w hw => sub_eq_zero.2 (?_ : ev w (x i) = ev w (z i))⟩
  · by_cases m : w ∈ X.conn <;> simp [Ad.ev_idem, m]
    exact (sub_eq_zero.1 (h i w m)).symm
  · simpa [Ad.ev_idem, show w ∉ X.conn from hw] using congrArg (ev w) (congrFun h i).symm

variable (X P Z x m) in
structure Fine (g : Af k) (v : n → Af k) : Prop where
  stay : ∀ l ∈ Z ∩ coset P x m, ∀ o ∈ box univ 0 1, l + g • o ∈ Z ∩ coset P x m
  tame : ∀ o ∈ box univ 0 1, (idem P - idem X.conn) * g * -(x ⬝ᵥ o) ∈ Ad.integralFiniteAdeles₈ k
  char : ∀ l ∈ coset P x m, (v - idem X.conn • x) ⬝ᵥ l ∈ Ad.integralFiniteAdeles₈ k
  tiny : ∀ z ∈ Z, v * idem X.connᶜ • z ∈ box univ 0 1

theorem tube_mem {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] {K : Set B} {U : Set C} (c : IsCompact K)
    (o : IsOpen U) (a : A) (f : A → B → C) (hf : Continuous fun z : A × B => f z.1 z.2) (h : ∀ b ∈ K, f a b ∈ U) : ∀ᶠ a in 𝓝 a, ∀ b ∈ K, f a b ∈ U :=
  c.eventually_forall_of_forall_eventually fun b m => (o.preimage hf).mem_nhds (h b m)

theorem eventually_fine (hZ : X.IsFin Z) (le : X.conn ⊆ P) (m0 : m ≠ 0) (x) :
    ∀ᶠ z in 𝓝 (idem X.conn * algebraMap k _ (m : k)⁻¹, idem X.conn • x), Fine X P Z x m z.1 z.2 := by
  obtain ⟨oZ, K, cK, eZ⟩ := fin_eq hZ
  obtain ⟨c, o, -⟩ := isSchwartz_schwartz P x m0
  have cb := isCompact_box (0 : n → Af k) 1
  have z : idem X.connᶜ * idem X.conn = 0 := Ad.ev_ext fun w => by simp +contextual [Ad.ev_idem]
  have h1 := tube_mem ((c.inter_left (s := Z) (eZ ▸ cK.isClosed.preimage (continuous_const_smul _))).prod cb) (oZ.inter o)
    (idem X.conn * algebraMap k _ (m : k)⁻¹) (fun g z => z.1 + g • z.2) (by fun_prop) (by
      rintro ⟨l, o⟩ ⟨⟨a, b, c⟩, d⟩
      refine ⟨?_, (Ad.box_congr (l := l) fun i w h => by simp [Ad.ev_idem, show w ∉ X.conn from mt (@le w) h]).2 b, fun u hu => ?_⟩
      · rw [eZ, mem_preimage, smul_add, smul_smul, ← mul_assoc, z, zero_mul, zero_smul, add_zero]; exact eZ.subset a
      rw [dotProduct_add, mul_add, AddChar.map_add_eq_mul, c u hu, one_mul]
      refine psi_eq_one_of_integral (mul_mem (idem_mem _) (sum_mem fun i _ => ?_))
      convert mul_mem (mul_mem (idem_mem X.conn) ((Ad.mem_box_univ (Nat.cast_ne_zero.2 m0)).1 hu i)) (Ad.mem_box_one.1 d i) using 1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring)
  have h2 := tube_mem cb Ad.isOpen_integral_finiteAdeles₂ (idem X.conn * algebraMap k _ (m : k)⁻¹) (fun g o => (idem P - idem X.conn) * g * -(x ⬝ᵥ o)) (by fun_prop)
    fun _ _ => by rw [← mul_assoc, sub_mul, idem_mul_of le, idem_mul_of le_rfl]; simp
  have h3 := tube_mem c Ad.isOpen_integral_finiteAdeles₂ (idem X.conn • x) (fun v l => (v - idem X.conn • x) ⬝ᵥ l) (by fun_prop) (by simp)
  have h4 := tube_mem cK (isClopen_box univ (0 : n → Af k) one_ne_zero).2 (idem X.conn • x) (fun v l => v * idem X.connᶜ • l) (by fun_prop)
    fun _ _ => by rw [smul_mul_smul_comm, mul_comm, z, zero_smul]; exact Ad.mem_box_self _ _
  filter_upwards [(h1.and h2).prod_nhds (h3.and h4)] with z h
  exact ⟨fun l a o b => h.1.1 (l, o) ⟨a, b⟩, h.1.2, h.2.1, fun l a => by simpa only [smul_smul, idem_mul_of le_rfl] using h.2.2 _ (eZ.subset a)⟩

theorem co_eq (y : n → k) (i) : X.co y i = X.b⁻¹.1 * algebraMap k _ (y i) := rfl

theorem Fine.cut {γ : k} {u : n → k} (h : Fine X P Z x m (X.b⁻¹.1 * algebraMap k _ γ) fun i => X.b.1 * algebraMap k _ (u i))
    (γ0 : γ ≠ 0) (u0 : ∀ i, u i ≠ 0) (hZ : X.IsFin Z) (hX : X.mixed = ∅) (hP : Tamely X P) (m0 : m ≠ 0) :
    ∃ (F : Finset (n → k)) (c : _ → ℂ), (∀ a ∈ F, IsCell X Z γ a u ∧ X.co a ∈ coset P x m ∧ X.ι (c a) * ∏ _ : n × X.Φ, (m : ℂ_[p]) ∈ Witt p) ∧
      ∀ y, Z.indicator (schwartz P x m) (X.co y) = ∑ a ∈ F, c a * (cellSet γ a).indicator (fun y => WeilPairingLegendre.etr (u ⬝ᵥ y)) y := by
  obtain ⟨g, eg⟩ := X.b⁻¹.isUnit.mul (γ0.isUnit.map (algebraMap k (Af k)))
  rw [← eg] at h
  let H := (Ad.boxGrp n univ (1 : k)).map (DistribSMul.toAddMonoidHom _ g.1)
  have oH : IsOpen (H : Set (n → Af k)) := g.isUnit.isOpenMap_smul _ (isClopen_box univ _ one_ne_zero).2
  have df : ∀ a y : n → k, X.co y - X.co a = g.1 • Ad.diag fun i => (y i - a i) / γ := fun a y => funext fun i => by
    rw [← _root_.map_sub, Pi.smul_apply, Ad.diag_apply, smul_eq_mul, eg, mul_assoc, ← _root_.map_mul, mul_div_cancel₀ _ γ0]; rfl
  have mem : ∀ a y, y ∈ cellSet γ a ↔ X.co y - X.co a ∈ H := fun a y => by
    rw [df]
    exact (((MulAction.injective g).mem_set_image (s := box univ 0 1)).trans (Ad.mem_box_one.trans (forall_congr' fun i => isIntegral_iff_algebraMap_mem_ints.symm))).symm
  have stay : ∀ l ∈ Z ∩ coset P x m, ∀ y, y - l ∈ H → y ∈ Z ∩ coset P x m := fun l a y ⟨o, b, e⟩ =>
    add_eq_of_eq_sub' e ▸ h.stay l a o b
  have uy : ∀ (y : n → k) i, X.b.1 * algebraMap k _ (u i) * X.co y i = algebraMap k _ (u i * y i) := fun y i => by
    rw [co_eq, mul_mul_mul_comm, Units.mul_inv, one_mul, _root_.map_mul]
  obtain ⟨F, le, bij⟩ := exists_subset_bijOn (X.co ⁻¹' (Z ∩ coset P x m)) (QuotientAddGroup.mk (s := H) ∘ X.co)
  lift F to Finset (n → k) using Finite.of_injOn (fun a ha => mem_image_of_mem _ (le ha).2) bij.injOn (finite_classes oH (isSchwartz_schwartz P x m0).1)
  refine ⟨F, fun a => ((∏ᶠ w ∈ P, FinitePlace.mk w (m : k) : ℝ) : ℂ) ^ Fintype.card n * psi k ((idem P - idem X.conn) * -(x ⬝ᵥ X.co a)),
    fun a ha => ⟨⟨γ0, u0, ⟨Homeomorph.subRight (X.co a) ⁻¹' H, fun y m => (stay _ (le ha) y m).1,
      (Homeomorph.isCompact_preimage _).2 ((isCompact_box 0 1).image (continuous_const_smul g.1)), oH.preimage (Homeomorph.continuous _),
      Set.ext fun y => (mem a y).symm⟩, fun y d => ?_, fun y m i => ?_⟩, (le ha).2, ?_⟩, fun y => ?_⟩
  · have := (h.stay _ (le ha) (idem X.connᶜ • Ad.diag fun i => (y i - a i) / γ) (Ad.mem_box_one.2 fun i => mem_disc_iff_idem_mul_mem_ints.1 (d i))).1
    obtain ⟨-, K, -, e⟩ := fin_eq hZ
    rw [smul_comm, ← df, e, mem_preimage, smul_add, smul_smul, idem_mul_of le_rfl, ← smul_add, add_sub_cancel] at this
    exact e.superset this
  · rw [mem_disc_iff_idem_mul_mem_ints, ← uy, mul_left_comm]; exact Ad.mem_box_one.1 (h.tiny _ m) i
  · convert mul_mem (pow_mem (hP.vol_mem hX m0) (Fintype.card n)) (hP.psi_mem (-(x ⬝ᵥ X.co a))) using 1
    simp only [_root_.map_mul X.ι, _root_.map_pow, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe]; ring
  rw [schwartz, indicator_indicator]
  by_cases hy : X.co y ∈ Z ∩ coset P x m
  swap
  · rw [indicator_of_notMem hy, Finset.sum_eq_zero fun a ha => by
      rw [indicator_of_notMem fun c => hy (stay _ (le ha) _ ((mem a y).1 c)), mul_zero]]
  obtain ⟨a, ha, e⟩ := bij.surjOn ⟨y, hy, rfl⟩
  have d := QuotientAddGroup.eq_iff_sub_mem.1 e.symm
  rw [indicator_of_mem hy, Finset.sum_eq_single_of_mem a ha fun b hb ne => by
      rw [indicator_of_notMem fun c => ne (bij.injOn hb ha (e.trans (QuotientAddGroup.eq_iff_sub_mem.2 ((mem b y).1 c))).symm), mul_zero],
    indicator_of_mem ((mem a y).2 d), mul_assoc,
    show WeilPairingLegendre.etr (u ⬝ᵥ y) = psi k (algebraMap k _ (-(u ⬝ᵥ y))) by rw [psi_algebraMap]; simp [WeilPairingLegendre.etr, WeilPairingLegendre.ex], ← AddChar.map_add_eq_mul]
  obtain ⟨o, ho, e⟩ := d
  have e : g.1 * x ⬝ᵥ o = x ⬝ᵥ X.co y - x ⬝ᵥ X.co a := by rw [← dotProduct_sub, ← e]; exact (dotProduct_smul g.1 x o).symm
  have e' : (fun i => X.b.1 * algebraMap k _ (u i)) ⬝ᵥ X.co y = algebraMap k _ (u ⬝ᵥ y) := by simp only [dotProduct, uy, map_sum]
  refine congrArg _ (Eq.trans ?_ (mul_one _))
  rw [← psi_eq_one_of_integral (add_mem (h.tame o ho) (h.char _ hy.2)), ← AddChar.map_add_eq_mul, sub_dotProduct, e', smul_dotProduct, smul_eq_mul,
    _root_.map_neg (algebraMap k (Af k))]
  exact congrArg _ (by linear_combination (idem P - idem X.conn) * e)

end ArtinSoluble.Z.K.Katz
