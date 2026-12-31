import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Part02

noncomputable section
namespace ProPGrothendieck.SO.D
open MulAction Subgroup Topology Filter Function AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SO.V
open scoped Classical
section
variable {p : ℕ} {B M I : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup M] {ρ : Representation ℤ B M} {F : Subgroup B}
section
variable (x : I → F)
def ee (q : B ⧸ F) (j : Option I) : Module.End ℤ (LocallyConstant (V.Sc F) M) := j.elim 1 fun j => rr M q (x j) - 1
theorem cosetOperator_commute_action {q r : B ⧸ F} (h : q ≠ r) (j) (v : F) : Commute (ee (M := M) x q j) (rr M r v) := by cases j; exacts [.one_left _, (rr_commute_of_ne h _ _).sub_left (.one_left _)]
theorem cosetOperator_commute_cosetOperator {q r : B ⧸ F} (h : q ≠ r) (i j) : Commute (ee (M := M) x q i) (ee (M := M) x r j) := by cases j; exacts [.one_right _, (cosetOperator_commute_action x h _ _).sub_right (.one_right _)]
variable [Fintype (B ⧸ F)]
def dd (a : B ⧸ F → Option I) : Module.End ℤ (LocallyConstant (V.Sc F) M) := Finset.univ.noncommProd (fun q => ee (M := M) x q (a q)) fun _ _ _ _ h => cosetOperator_commute_cosetOperator x h _ _
theorem productOperator_update (a : B ⧸ F → Option I) (q) : dd (M := M) x a = ee (M := M) x q (a q) * dd (M := M) x (update a q none) ∧ dd (M := M) x a = dd (M := M) x (update a q none) * ee (M := M) x q (a q) := by
  have e : dd (M := M) x (update a q none) = (Finset.univ.erase q).noncommProd (fun q => ee (M := M) x q (a q)) fun _ _ _ _ h => cosetOperator_commute_cosetOperator x h _ _ := by
    refine (Finset.mul_noncommProd_erase _ (Finset.mem_univ q) _ _).symm.trans ?_
    rw [update_self]
    exact (one_mul _).trans (Finset.noncommProd_congr rfl (fun r m => by rw [update_of_ne (Finset.ne_of_mem_erase m)]) _)
  rw [e]; exact ⟨(Finset.mul_noncommProd_erase _ (Finset.mem_univ q) _ _).symm, (Finset.noncommProd_erase_mul _ (Finset.mem_univ q) _ _).symm⟩
def sz (a : B ⧸ F → Option I) : ℕ := (Finset.univ.filter (a · ≠ none)).card
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem sz_up {a : B ⧸ F → Option I} {q} (h : a q ≠ none) : sz a = sz (update a q none) + 1 := by
  rw [sz, sz, ← Finset.card_erase_add_one (a := q) (by simpa)]; congr 2; ext r; by_cases e : r = q <;> simp [e]
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem sz_ind {P : (B ⧸ F → Option I) → Prop} (h0 : P fun _ => none) (h : ∀ a q j, a q = some j → P (update a q none) → P a) (a) : P a := by
  induction' e : sz a with m ih generalizing a
  · exact (funext fun q => by_contra fun o => by simp [sz_up o] at e : a = fun _ => none) ▸ h0
  obtain ⟨q, o⟩ := Finset.card_pos.1 (e ▸ m.succ_pos : 0 < sz a)
  have o := (Finset.mem_filter.1 o).2
  exact (Option.ne_none_iff_exists'.1 o).elim fun j r => h a q j r (ih _ (by have := sz_up o; omega))
theorem productOperator_zero : dd (M := M) x (fun _ => none) = 1 := (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _)
theorem productOperator_smul [DiscreteTopology (B ⧸ F)] (b : B) (a : B ⧸ F → Option I) (f) : dd (M := M) x a (fn (V.Sc F) ρ b f) = fn (V.Sc F) ρ b (dd (M := M) x (fun q => a (b⁻¹⁻¹ • q)) f) := by
  induction a using sz_ind with
  | h0 => simp [productOperator_zero]
  | h a q j e ih =>
    rw [(productOperator_update (M := M) x a q).1, (productOperator_update (M := M) x (fun q => a (b⁻¹⁻¹ • q)) (b⁻¹ • q)).1, Module.End.mul_apply, Module.End.mul_apply, ih, inv_smul_smul, e,
      show update (fun q => a (b⁻¹⁻¹ • q)) (b⁻¹ • q) none = fun r => update a q none (b⁻¹⁻¹ • r) from funext fun r => by simp [update_apply, eq_inv_smul_iff]]
    generalize dd (M := M) x (fun r => update a q none (b⁻¹⁻¹ • r)) f = φ
    ext y; change ρ b (φ (b⁻¹ • rt q (x j) y)) - ρ b (φ _) = ρ b (φ (rt _ _ _) - φ _)
    rw [inv_smul_rightTranslate, map_sub]; rfl
theorem coset_system_induction (de : Dense (Subgroup.closure (Set.range x) : Set F)) {f : LocallyConstant (V.Sc F) M} (J : Finset (B ⧸ F)) (h : ∀ q ∈ J, ∀ j, ee (M := M) x q (some j) f = 0) (y y' : V.Sc F) (e : ∀ q ∉ J, y.1 q = y'.1 q) : f y = f y' := by
  induction J using Finset.induction_on generalizing y with
  | empty => rw [Subtype.ext (funext fun q => e q (by simp) : y.1 = y'.1)]
  | insert q J _ ih =>
    have : ∀ u, f (rt q u y) = f y := fun u => de.induction (P := fun u => f (rt q u y) = f y) (fun u m => DFunLike.congr_fun (show rr M q u f = f from
      (closure_le ((stabilizer _ f).comap (rr M q).toHomUnits)).2 (by rintro _ ⟨j, rfl⟩; exact sub_eq_zero.1 (h q (by simp) j)) m) y) ((f.2.comp_continuous ((continuous_rightTranslate₂ q).comp (continuous_id.prodMk continuous_const))).isClosed_fiber _) u
    rw [← this ⟨(y.1 q)⁻¹ * y'.1 q, QuotientGroup.eq.1 ((y.2 q).trans (y'.2 q).symm)⟩]
    refine ih (fun r m => h r (by simp [m])) _ fun r m => ?_
    by_cases o : r = q
    · simp [rt, o]
    · simp [rt, o, e r (by simp [o, m])]
variable [CompactSpace (V.Sc F)] (de : Dense (Subgroup.closure (Set.range x) : Set F)) (tM : ∀ f : LocallyConstant (V.Sc F) M, ∃ k, p ^ k • f = 0)
  (fz : ∀ τ : Representation ℤ F (LocallyConstant (V.Sc F) M), IsSmoothPrimaryTorsion p τ → ∀ j φ, ∃ d, Z1 ⊤ τ d ∧ d ∘ x = fun i => if i = j then φ else 0)
include de tM fz
omit [Fintype (B ⧸ F)] in
theorem exists_coset_system_solution_single (q j) (φ : LocallyConstant (V.Sc F) M) : ∃ f, (∀ i, ee (M := M) x q (some i) f = if i = j then φ else 0) ∧ ∀ r ≠ q, ∀ i, ee (M := M) x r (some i) φ = 0 → ee (M := M) x r (some i) f = 0 := by
  obtain ⟨d, hd, e⟩ := fz (rr M q) (fun f => ⟨by
    convert (isLocallyConstant_of_uncurry (f := fun u y => f (rt q u y)) (f.2.comp_continuous (continuous_rightTranslate₂ q))).isOpen_fiber f using 3; exact DFunLike.ext'_iff, tM f⟩) j φ
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  let v : V.Sc F → F := fun y => ⟨q.out⁻¹ * y.1 q, QuotientGroup.eq.1 (q.out_eq.trans (y.2 q).symm)⟩
  have cv : Continuous v := (continuous_const.mul ((continuous_apply q).comp continuous_subtype_val)).subtype_mk _
  refine ⟨⟨fun y => -d (v y)⁻¹ y, ((isLocallyConstant_uncurry ld).comp_continuous (cv.inv.prodMk continuous_id)).neg⟩, fun i => LocallyConstant.ext fun y => ?_, fun r n i h => LocallyConstant.ext fun y => ?_⟩
  · have a : d (x i * (v (rt q (x i) y))⁻¹) y = d (x i) y + d (v (rt q (x i) y))⁻¹ (rt q (x i) y) := DFunLike.congr_fun (cd _ _) y
    rw [show x i * (v (rt q (x i) y))⁻¹ = (v y)⁻¹ from Subtype.ext (by simp [v, rt, mul_assoc])] at a
    change -d (v (rt q (x i) y))⁻¹ (rt q (x i) y) - -d (v y)⁻¹ y = _
    rw [a, ← congrFun e i]; simp
  · have k : ∀ u, ee (M := M) x r (some i) (d u) = 0 := fun u => de.induction (P := fun u => ee (M := M) x r (some i) (d u) = 0) (fun u m => by
      have c : ∀ u f, ee (M := M) x r (some i) (rr M q u f) = rr M q u (ee (M := M) x r (some i) f) := fun u f => LinearMap.congr_fun (cosetOperator_commute_action x n (some i) u) f
      induction m using closure_induction with
      | mem u m => obtain ⟨l, rfl⟩ := m; rw [show d (x l) = _ from congrFun e l]; split_ifs; exacts [h, map_zero _]
      | one => rw [hd.one, map_zero]
      | mul u w _ _ a b => rw [cd, map_add, c, a, b, map_zero, add_zero]
      | inv u _ a => simpa [hd.one, c, a] using (congrArg (ee (M := M) x r (some i)) (cd u⁻¹ u)).symm) ((ld.comp _).isClosed_fiber _) u
    change -d (v (rt r (x i) y))⁻¹ (rt r (x i) y) - -d (v y)⁻¹ y = 0
    rw [show v (rt r (x i) y) = v y from Subtype.ext (by simp [v, rt, n.symm]), neg_sub_neg, sub_eq_zero]
    exact (sub_eq_zero.1 (DFunLike.congr_fun (k _) y)).symm
theorem exists_productOperator_solution (a : B ⧸ F → Option I) (φ : LocallyConstant (V.Sc F) M) : ∃ f, dd (M := M) x a f = φ ∧ ∀ r i, (a r = none → ee (M := M) x r (some i) φ = 0) → a r ≠ some i → ee (M := M) x r (some i) f = 0 := by
  induction a using sz_ind generalizing φ with
  | h0 => exact ⟨φ, by simp [productOperator_zero], fun r i h _ => h rfl⟩
  | h a q j e ih =>
    obtain ⟨g, g1, g2⟩ := exists_coset_system_solution_single x de tM fz q j φ
    obtain ⟨f, f1, f2⟩ := ih g
    refine ⟨f, by rw [(productOperator_update (M := M) x a q).1, Module.End.mul_apply, f1, e, g1, if_pos rfl], fun r i h o => ?_⟩
    by_cases c : r = q
    · exact f2 r i (fun _ => by rw [c, g1, if_neg fun t => o (by rw [c, e, t])]) (by simp [c])
    · exact f2 r i (fun t => g2 r c i (h (by rwa [update_of_ne c] at t))) (by rwa [update_of_ne c])
end
variable [Fintype (B ⧸ F)] {n : Set (Option I)}
def nm (a : B ⧸ F → Option I) (y : V.Sc F) : V.Sc F := ⟨fun q => if a q = none then q.out else y.1 q, fun q => by dsimp only; split_ifs; exacts [q.out_eq, y.2 q]⟩
variable (F n) in
def FixedCosetCell (m : ℕ) := {c : (B ⧸ F → Option I) × V.Sc F // (sz c.1 = m ∧ ∀ q, c.1 q ∈ n) ∧ nm c.1 c.2 = c.2}
def ce {m} (a : B ⧸ F → Option I) (h : sz a = m ∧ ∀ q, a q ∈ n) (y : V.Sc F) : FixedCosetCell F n m := ⟨(a, nm a y), h, Subtype.ext (funext fun q => by simp only [nm]; split_ifs <;> rfl)⟩
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem size_comp_smul₂ (b : B) (a : B ⧸ F → Option I) : sz (fun q => a (b • q)) = sz a := Finset.card_equiv (toPerm b) (by simp)
omit [TopologicalSpace B] [IsTopologicalGroup B] [Fintype (B ⧸ F)] in
theorem normalize_smul₂ (b : B) (a : B ⧸ F → Option I) (y) : nm (fun q => a (b⁻¹ • q)) (b • nm a y) = nm (fun q => a (b⁻¹ • q)) (b • y) := Subtype.ext (funext fun q => by
  change ite _ _ (b * ite _ _ _) = ite _ _ (b * _); split_ifs <;> rfl)
instance (m) : MulAction B (FixedCosetCell F n m) where
  smul b c := ce (fun q => c.1.1 (b⁻¹ • q)) ⟨(size_comp_smul₂ _ _).trans c.2.1.1, fun _ => c.2.1.2 _⟩ (b • c.1.2)
  one_smul c := Subtype.ext (show (fun q => c.1.1 (1⁻¹ • q), nm (fun q => c.1.1 (1⁻¹ • q)) (1 • c.1.2)) = _ by simp [c.2.2])
  mul_smul a b c := Subtype.ext (show (fun q => c.1.1 ((a * b)⁻¹ • q), nm (fun q => c.1.1 ((a * b)⁻¹ • q)) ((a * b) • c.1.2)) = (fun q => c.1.1 (b⁻¹ • a⁻¹ • q), nm (fun q => c.1.1 (b⁻¹ • a⁻¹ • q)) (a • nm (fun q => c.1.1 (b⁻¹ • q)) (b • c.1.2))) by
    rw [normalize_smul₂ a fun q => c.1.1 (b⁻¹ • q)]; simp [mul_smul])
attribute [local irreducible] dd
end
attribute [local irreducible] dd
theorem locallyConstantCochain_inf : ForallProfiniteGroups fun p _ B _ _ => ∀ F : Subgroup B, IsOpen (F : Set B) → F.Normal → H2 p F → ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S) (_ : TotallyDisconnectedSpace S) (_ : MulAction B S) (_ : ContinuousSMul B S), Nonempty S ∧ (∀ s : S, Finite (stabilizer B s)) ∧
  ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ B M), IsSmoothPrimaryTorsion p ρ → NoFiniteSubgroupCohomology ρ .univ → ∀ z : B → S → M, IsLocallyConstant z.uncurry → (∀ g h s s', d1 ρ z g h s = d1 ρ z g h s') → ∃ w, IsLocallyConstant w ∧ ∀ g s s', z g s - d0 ρ w g s = z g s' - d0 ρ w g s' := by
  intro p _ B _ _ _ _ pr F o nF fr
  have := profinite_of_isClosed₃ (isClosed_of_isOpen F o)
  have : FirstCountableTopology F := Topology.IsInducing.subtypeVal.firstCountableTopology
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  have : DiscreteTopology (B ⧸ F) := QuotientGroup.discreteTopology o
  have : CompactSpace (V.Sc F) := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [Set.setOf_forall]; exact isClosed_iInter fun q => isClosed_eq (QuotientGroup.continuous_mk.comp (continuous_apply q)) continuous_const : IsClosed {y : B ⧸ F → B | ∀ q, (y q : B ⧸ F) = q}))
  obtain ⟨I, x, tx, dx, H⟩ := basisTendingToOne_holds p F (pro_sub pr F) fr
  refine ⟨V.Sc F, _, ‹_›, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟨Quotient.out, Quotient.out_eq⟩⟩, fun y => finite_of_mul_eq_or_smul_ne _ 1 y.1 fun b m => .inl (congrFun (congrArg Subtype.val m) 1), fun M _ ρ h ac z lz cz => ?_⟩
  suffices ∀ m (z : B → LocallyConstant (V.Sc F) M), IsLocallyConstant z → (∀ g k, z g + fn (V.Sc F) ρ g (z k) - z (g * k) ∈ cs (V.Sc F) M) → (∀ a g, m < sz a → dd (M := M) x a (z g) = 0) →
      ∃ w : LocallyConstant (V.Sc F) M, ∀ g y y', (z g - (fn (V.Sc F) ρ g w - w)) y = (z g - (fn (V.Sc F) ρ g w - w)) y' by
    obtain ⟨w, hw⟩ := this _ (cu lz) (isLocallyConstant_curry₃ lz) (fun g k => ⟨_, LocallyConstant.ext (cz g k ⟨Quotient.out, Quotient.out_eq⟩)⟩) fun a g l => absurd (Finset.card_le_univ _) l.not_ge
    exact ⟨w, w.2, hw⟩
  have nx : ∀ {m f a}, sz a = m → (∀ a, m < sz a → dd (M := M) x a f = 0) → ∀ y, dd (M := M) x a f (nm a y) = dd (M := M) x a f y := fun {m f a} e k y => coset_system_induction x dx (Finset.univ.filter (a · = none)) (fun q l j => by
    have l := (Finset.mem_filter.1 l).2
    have u : update (update a q (some j)) q none = a := by rw [update_idem, ← l, update_eq_self]
    have := k (update a q (some j)) (by rw [sz_up (q := q) (by simp), u]; omega)
    rwa [(productOperator_update (M := M) x _ q).1, u, update_self] at this) _ _ fun q l => if_neg (by simpa using l)
  let : TopologicalSpace (Option I) := ⊥
  have : DiscreteTopology (Option I) := ⟨rfl⟩
  have cn : Continuous fun c : (B ⧸ F → Option I) × V.Sc F => nm c.1 c.2 := continuous_prod_of_discrete_left.2 fun a => Continuous.subtype_mk (continuous_pi fun q => by
    by_cases e : a q = none <;> simp only [e, if_true, if_false]; exacts [continuous_const, (continuous_apply q).comp continuous_subtype_val]) _
  intro m
  induction m with
  | zero =>
    refine fun z _ _ k => ⟨0, fun g y y' => ?_⟩
    have := nx (a := fun _ => none) (by simp [sz]) fun a => k a g
    rw [productOperator_zero] at this
    simpa using (this y).symm.trans (this y')
  | succ m ih =>
    intro z lz cz k
    obtain ⟨n, fn', hn⟩ : ∃ n : Set (Option I), n.Finite ∧ ∀ a g q, a q ∉ n → dd (M := M) x a (z g) = 0 := by
      have := (eventually_all_finite lz.range_finite).2 fun f _ => eventually_all.2 fun q => eventually_cofinite_eq_of_isLocallyConstant tx (isLocallyConstant_of_uncurry (f := fun u y => f (rt q u y)) (f.2.comp_continuous (continuous_rightTranslate₂ q)))
      refine ⟨insert none (some '' _), (Set.Finite.image _ this).insert _, fun a g q r => ?_⟩
      obtain ⟨i, e⟩ := Option.ne_none_iff_exists'.1 fun e => r (.inl e)
      rw [(productOperator_update (M := M) x _ q).2, Module.End.mul_apply, e, show ee (M := M) x q (some i) (z g) = 0 from LocallyConstant.ext fun y => sub_eq_zero.2 ((congrFun (not_not.1 (fun s => r (.inr ⟨i, s, e.symm⟩)) _ ⟨g, rfl⟩ q) y).trans (congrArg _ (rightTranslate_one₁₄ q y))), map_zero]
    have fa : {a : B ⧸ F → Option I | sz a = m + 1 ∧ ∀ q, a q ∈ n}.Finite := (Set.Finite.pi' fun _ => fn').subset fun _ h => h.2
    have : Fintype {a : B ⧸ F → Option I // sz a = m + 1 ∧ ∀ q, a q ∈ n} := fa.fintype
    let : TopologicalSpace (FixedCosetCell F n (m + 1)) := instTopologicalSpaceSubtype
    have : T2Space (FixedCosetCell F n (m + 1)) := inferInstanceAs (T2Space (Subtype _))
    have : TotallyDisconnectedSpace (FixedCosetCell F n (m + 1)) := Subtype.totallyDisconnectedSpace
    have : CompactSpace (FixedCosetCell F n (m + 1)) := isCompact_iff_compactSpace.1 (show IsCompact {c : (B ⧸ F → Option I) × V.Sc F | (sz c.1 = m + 1 ∧ ∀ q, c.1 q ∈ n) ∧ nm c.1 c.2 = c.2} from (fa.isCompact.prod isCompact_univ).of_isClosed_subset (((isClosed_discrete {a | sz a = m + 1 ∧ ∀ q, a q ∈ n}).preimage continuous_fst).inter (isClosed_eq cn continuous_snd)) fun _ h => ⟨h.1, trivial⟩)
    have cv : Continuous fun a : B × FixedCosetCell F n (m + 1) => a.2.1 := continuous_subtype_val.comp continuous_snd
    have ca := continuous_pi (continuous_apply_inv_smul continuous_fst cv.fst)
    have : ContinuousSMul B (FixedCosetCell F n (m + 1)) := ⟨(ca.prodMk (cn.comp (ca.prodMk (continuous_fst.smul cv.snd)))).subtype_mk _⟩
    have ex : ∀ a : B ⧸ F → Option I, m + 1 ≤ sz a → ∃ q j, a q = some j := fun a e => by
      obtain ⟨q, l⟩ := Finset.card_pos.1 (m.succ_pos.trans_le e)
      exact ⟨q, Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 l).2⟩
    have lZ : IsLocallyConstant (fun g (c : FixedCosetCell F n (m + 1)) => dd (M := M) x c.1.1 (z g) c.1.2).uncurry :=
      (isLocallyConstant_uncurry (z := fun a : B × FixedCosetCell F n (m + 1) => dd (M := M) x a.2.1.1 (z a.1)) (IsLocallyConstant.comp₂ (f := fun a : B × FixedCosetCell F n (m + 1) => a.2.1.1) (g := fun a => z a.1) ((IsLocallyConstant.iff_continuous _).2 cv.fst)
        (lz.comp_continuous continuous_fst) fun a f => dd (M := M) x a f)).comp_continuous (f := fun a : B × FixedCosetCell F n (m + 1) => (a, a.2.1.2)) (continuous_id.prodMk cv.snd)
    have cZ : d1 ρ (fun g (c : FixedCosetCell F n (m + 1)) => dd (M := M) x c.1.1 (z g) c.1.2) = 0 := by
      ext g l c
      obtain ⟨r, hr⟩ := cz g l
      obtain ⟨q, j, e⟩ := ex _ c.2.1.1.ge
      have := DFunLike.congr_fun (congrArg (dd (M := M) x c.1.1) hr) c.1.2
      rw [map_sub, map_add, productOperator_smul, (productOperator_update (M := M) x _ q).2, e, Module.End.mul_apply, show ee (M := M) x q (some j) (LocallyConstant.constₗ ℤ r) = 0 from sub_self _, map_zero, ← e, ← (productOperator_update (M := M) x _ q).2] at this
      have e2 := nx ((size_comp_smul₂ g⁻¹⁻¹ _).trans c.2.1.1) (k · l) (g⁻¹ • c.1.2)
      change dd (M := M) x c.1.1 (z g) c.1.2 + ρ g (dd (M := M) x (fun q => c.1.1 (g⁻¹⁻¹ • q)) (z l) (nm (fun q => c.1.1 (g⁻¹⁻¹ • q)) (g⁻¹ • c.1.2))) - dd (M := M) x c.1.1 (z (g * l)) c.1.2 = 0
      rw [e2]; exact this.symm
    obtain ⟨w, lw, ew⟩ := lo_core h lZ cZ fun c => by
      obtain ⟨q, j, e⟩ := ex _ c.2.1.1.ge
      refine (ac _ (fun g => dd (M := M) x c.1.1 (z g) c.1.2) (finite_of_mul_eq_or_smul_ne _ q c.1.2.1 fun b l => or_iff_not_imp_right.2 fun s => ?_) ⟨lZ.comp_continuous (continuous_subtype_val.prodMk continuous_const), fun g a l _ => ?_⟩ fun _ _ => trivial).imp fun _ o => o.2
      · exact (if_neg (show ¬ c.1.1 (b⁻¹ • q) = none by rw [not_not.1 s, e]; simp)).symm.trans (congrArg (fun c : FixedCosetCell F n (m + 1) => c.1.2.1 q) l)
      · have := sub_eq_zero.1 (congrFun (congrFun (congrFun cZ g) l) c)
        rw [show g⁻¹ • c = c from inv_mem a] at this; exact this.symm
    choose f f1 f2 using fun a : {a // sz a = m + 1 ∧ ∀ q, a q ∈ n} => exists_productOperator_solution x dx (fun f => (h.fn f).2) (fun τ s j φ => ((H _ τ s).1 (.single j φ)).imp fun _ u => ⟨u.1, u.2.trans (funext fun i => by simp [Finsupp.single_apply, eq_comm])⟩) a.1
      ⟨fun y => w (ce a.1 a.2 y), lw.comp_continuous ((continuous_const.prodMk (cn.comp (continuous_const.prodMk continuous_id))).subtype_mk _)⟩
    have f3 : ∀ a a', m + 1 ≤ sz a' → a' ≠ a.1 → dd (M := M) x a' (f a) = 0 := fun a a' l e => by
      obtain ⟨r, i, u, v⟩ : ∃ r i, a' r = some i ∧ a.1 r ≠ some i := by
        by_contra! c
        have := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter (a' · ≠ none)) (t := Finset.univ.filter (a.1 · ≠ none)) (fun r => by cases u : a' r; exacts [by simp [u], by simp [c r _ u]]) (a.2.1.trans_le l)
        refine e (funext fun r => ?_)
        cases u : a' r
        exacts [by simpa [u, eq_comm] using Finset.ext_iff.1 this r, (c r _ u).symm]
      rw [(productOperator_update (M := M) x _ r).2, Module.End.mul_apply, u, f2 a r i (fun s => LocallyConstant.ext fun y => sub_eq_zero.2 (congrArg w (Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun q => ?_)))))) v, map_zero]
      by_cases c : q = r <;> simp [ce, nm, rt, c, s]
    have f4 : ∀ a (e : sz a = m + 1 ∧ ∀ q, a q ∈ n) y, dd (M := M) x a (∑ a, f a) y = w (ce a e y) := fun a e y => by
      rw [map_sum, Finset.sum_eq_single ⟨a, e⟩ (fun b _ s => f3 b a e.1.ge fun u => s (Subtype.ext u.symm)) (by simp)]; exact DFunLike.congr_fun (f1 ⟨a, e⟩) y
    have f5 : ∀ a, m < sz a → ¬ (sz a = m + 1 ∧ ∀ q, a q ∈ n) → dd (M := M) x a (∑ a, f a) = 0 := fun a l e => by rw [map_sum]; exact Finset.sum_eq_zero fun b _ => f3 b a l fun u => e (u ▸ b.2)
    generalize ∑ a, f a = W at f4 f5
    obtain ⟨v, hv⟩ := ih (fun g => z g - (fn (V.Sc F) ρ g W - W)) (lz.sub ((h.fn.lc continuous_id (.const W)).sub (.const W))) (fun g l => by convert cz g l using 1; simp only [map_sub, map_mul, Module.End.mul_apply]; abel) fun a g l => by
      rw [map_sub, map_sub, productOperator_smul]
      by_cases e : sz a = m + 1 ∧ ∀ q, a q ∈ n
      · ext y
        change dd (M := M) x a (z g) y - (ρ g (dd (M := M) x _ W _) - dd (M := M) x a W y) = 0
        rw [← nx e.1 (k · g), f4 _ ⟨(size_comp_smul₂ _ _).trans e.1, fun _ => e.2 _⟩, f4 _ e, sub_eq_zero]
        exact (congrFun (congrFun ew g) (ce a e y)).trans (congrArg (fun c => ρ g (w c) - w (ce a e y)) (Subtype.ext (Prod.ext rfl (normalize_smul₂ g⁻¹ a y))))
      · rw [(not_and_or.1 e).elim (fun s => k a g (by omega)) fun s => (not_forall.1 s).elim (hn a g), f5 a l e, f5 _ (by rwa [size_comp_smul₂]) fun s => e ⟨(size_comp_smul₂ _ _).symm.trans s.1, fun q => by simpa using s.2 (g⁻¹ • q)⟩]; simp
    exact ⟨W + v, fun g => by convert hv g using 4 <;> (rw [map_add]; abel)⟩
theorem openNormalModuleStatement_holds : OpenNormalModuleStatement := by
  intro p _ B _ _ _ _ pr F o n fr M N _ _ ρ τ π d h su e a1 a2 hd
  obtain ⟨S, _, _, _, _, _, _, ⟨s₀⟩, fs, H⟩ := locallyConstantCochain_inf p B pr F o n fr
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  obtain ⟨σ, hσ⟩ := su.hasRightInverse
  obtain ⟨w, lw, ew⟩ := lo_core (S := S) (z := fun g _ => d g) (h.of_surj π su e) (ld.comp_continuous continuous_fst) (by ext g k y; simp [d1, cd]) fun y =>
    (a2 _ d (fs y) ⟨ld.comp_continuous continuous_subtype_val, fun g _ k _ => cd g k⟩ fun _ _ => trivial).imp fun _ o => o.2
  have pw : ∀ g y, π (d0 ρ (σ ∘ w) g y) = d g := fun g y => by simpa [d0, e, hσ _] using (congrFun (congrFun ew g) y).symm
  obtain ⟨v, lv, hv⟩ := H π.ker (kr ρ π e) (h.kr e) (fun A x f z _ => by
      obtain ⟨m, a, b⟩ := a1 A (x ·) f ⟨z.1.comp _, fun g a k b => congrArg Subtype.val (z.2 g a k b)⟩ fun a _ => (x a).2
      exact ⟨⟨m, a⟩, trivial, fun g o => Subtype.ext (b g o)⟩) (fun g y => ⟨d0 ρ (σ ∘ w) g y - σ (d g), by simp [pw, hσ _]⟩)
    (.desc _ Subtype.val ((h.d0 (lw.comp σ)).sub ((ld.comp σ).comp_continuous continuous_fst)) Subtype.val_injective) fun g k y y' => Subtype.ext (by
      change _ - _ + ρ g (_ - _) - (_ - _) = _ - _ + ρ g (_ - _) - (_ - _)
      simp [d0, mul_smul]; abel)
  have q : ∀ g y, d0 ρ (σ ∘ w - Subtype.val ∘ v) g y = d0 ρ (σ ∘ w - Subtype.val ∘ v) g s₀ := fun g y => by
    have : d0 ρ (σ ∘ w) g y - σ (d g) - (ρ g (v (g⁻¹ • y)) - v y) = d0 ρ (σ ∘ w) g s₀ - σ (d g) - (ρ g (v (g⁻¹ • s₀)) - v s₀) := congrArg Subtype.val (hv g y s₀)
    simp only [d0, Pi.sub_apply, map_sub, Function.comp] at this ⊢
    linear_combination (norm := abel) this
  refine ⟨(d0 ρ (σ ∘ w - Subtype.val ∘ v) · s₀), z1_top.2 ⟨(h.d0 ((lw.comp σ).sub (lv.comp _))).comp_continuous (continuous_id.prodMk continuous_const), fun g k => ?_⟩, funext fun g => ?_⟩
  · rw [← q k (g⁻¹ • s₀)]; exact (sub_eq_zero.1 (congrFun (congrFun (congrFun (d1_d0 _) g) k) s₀)).symm
  · have z : ∀ y, π (v y) = 0 := fun y => (v y).2
    simpa [d0, e, z] using pw g s₀
theorem sd_holds : SubgroupCohomologyStatement := by
  intro p _ B _ _ _ _ pr S _ _ _ _ _ _ F o n ⟨s₀⟩ u fr M _ ρ h
  refine (fun su => ⟨su, fun c hc hs => ?_⟩ : _ → _ ∧ _) fun z lz cz => ?_
  · have := F.quotient_finite_of_isOpen o
    have := Fintype.ofFinite (B ⧸ F)
    obtain ⟨z, hz⟩ := lo_two (S := S) (c := fun g k => .const S (c g k)) h ⟨hc.1.comp _, fun g k l => LocallyConstant.ext fun _ => hc.2 g k l⟩ hs
    obtain ⟨lz, cz⟩ := isCoboundaryOn_top_iff.1 hz
    replace cz : ∀ g k y, c g k = d1 ρ (fun g => ⇑(z g)) g k y := fun g k => DFunLike.congr_fun (cz g k)
    obtain ⟨y, v, ly, cy, e⟩ := su (fun g => z g) (isLocallyConstant_uncurry lz) fun g k a b => (cz g k a).symm.trans (cz g k b)
    refine ⟨v, isCoboundaryOn_top_iff.2 ⟨?_, fun g k => ?_⟩⟩
    · convert (lz.comp (· s₀)).sub ((isLocallyConstant_of_uncurry ly).comp fun f => ∑ᶠ q, f (q, s₀)) using 1
      exact funext fun g => eq_sub_of_add_eq (e g s₀).symm
    · have : ∑ q, y (g * k) (q, s₀) = ∑ q, y g (q, s₀) + ∑ q, ρ g (y k (q, g⁻¹ • s₀)) := by
        rw [← Equiv.sum_comp (toPerm g⁻¹) fun q => ρ g (y k (q, g⁻¹ • s₀)), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => (sub_eq_zero.1 (congrFun (congrFun (congrFun cy g) k) (q, s₀))).symm
      simp only [cz g k s₀, d1, e, finsum_eq_sum_of_fintype, this, map_add, map_sum]; abel
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  have : DiscreteTopology (B ⧸ F) := QuotientGroup.discreteTopology o
  classical
  let π : LocallyConstant (B ⧸ F) M →+ M := .mk' (∑ q, · q) fun _ _ => Finset.sum_add_distrib
  have e : ∀ g m, π (fn _ ρ g m) = ρ g (π m) := fun g m => (Equiv.sum_comp (toPerm g⁻¹) fun q => ρ g (m q)).trans (map_sum _ _ _).symm
  obtain ⟨d, hd, ed⟩ := openNormalModuleStatement_holds p B pr F o n fr _ _ (dq S (fn (B ⧸ F) ρ)) (dq S ρ) (dm π) ((cs S M).mkQ ∘ cu lz) h.fn.dq
    ((cs S M).mkQ_surjective.forall.2 fun f => ⟨(cs S _).mkQ (f.map fun m => ⟨Pi.single 1 m, .of_discrete _⟩), congrArg (cs S M).mkQ (LocallyConstant.ext fun y => by simp [π])⟩)
    (fun g => (cs S _).mkQ_surjective.forall.2 fun f => congrArg (cs S M).mkQ (LocallyConstant.ext fun y => e g _)) (noFiniteSubgroupCohomology_quotient h.fn u π e)
    (fun A x f a _ => (noFiniteSubgroupCohomology_quotient (τ := ρ) h u 0 (by simp) A x f a fun a _ => (cs S M).mkQ_surjective.forall.2 (fun _ => rfl) (x a)).imp fun _ o => ⟨trivial, o.2⟩)
    (z1_top.2 ⟨(isLocallyConstant_curry₃ lz).comp _, fun g k => (mkQ_eq_iff_exists_add_const.2 ⟨d1 ρ z g k s₀, fun y => eq_add_of_sub_eq' (cz g k y s₀)⟩).symm⟩)
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  obtain ⟨c, hc, ec⟩ := exists_obstruction_twoCocycle (ρ := fn (B ⧸ F) ρ) (h.fn.fn (S := S)) (LocallyConstant.constₗ ℤ).toAddMonoidHom (fun _ _ q => DFunLike.congr_fun q s₀) (fun _ _ => rfl) (ld.comp (nu s₀ ·)) fun g k =>
    (Submodule.Quotient.eq (cs S _)).1 (show (cs S _).mkQ (nu s₀ (d g)) + dq S (fn (B ⧸ F) ρ) g ((cs S _).mkQ (nu s₀ (d k))) = (cs S _).mkQ (nu s₀ (d (g * k))) by simp only [(nu_mk s₀ _).1, cd])
  obtain ⟨v, hv⟩ := lo_two h hc fun q => by
    have st : stabilizer B q = F := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact Subgroup.ext fun g => show (g : B ⧸ F) * x = x ↔ _ by simp
    have := profinite_of_isClosed₃ (isClosed_of_isOpen F o)
    have : FirstCountableTopology F := Topology.IsInducing.subtypeVal.firstCountableTopology
    obtain ⟨_, _, -, -, H⟩ := basisTendingToOne_holds p F (pro_sub pr F) fr
    obtain ⟨v, hv⟩ := (H M (ρ.comp F.subtype) (h.comp _ continuous_subtype_val)).2 (fun a b => c a b q) ⟨(hc.1.comp (· q)).comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val), fun g k l => by
      have := DFunLike.congr_fun (hc.2 g k l) q
      rwa [LocallyConstant.add_apply, fn_apply, show (g : B)⁻¹ • q = q from st.ge (inv_mem g.2)] at this⟩
    rw [st]
    exact ⟨Function.extend Subtype.val v 0, by simpa only [Subtype.val_injective.extend_apply] using (isCoboundaryOn_top_iff.1 hv).1, fun g a k b => by
      have := (isCoboundaryOn_top_iff.1 hv).2 ⟨g, a⟩ ⟨k, b⟩
      simp only [← Subtype.val_injective.extend_apply v 0] at this; exact this⟩
  obtain ⟨lv, cv⟩ := isCoboundaryOn_top_iff.1 hv
  choose r hr using fun g => mkQ_eq_iff_exists_add_const.1 (show (cs S M).mkQ (cu lz g) = dm π ((cs S _).mkQ (nu s₀ (d g))) by rw [(nu_mk s₀ _).1]; exact (congrFun ed g).symm)
  refine ⟨fun g a => nu s₀ (d g) a.2 a.1 - v g a.1, fun g => r g + π (v g), (isLocallyConstant_uncurry ((isLocallyConstant_uncurry (ld.comp (nu s₀ ·))).sub (lv.comp_continuous continuous_fst))).comp_continuous ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst), ?_, fun g y => ?_⟩
  · ext g k ⟨q, y⟩
    have a : c g k q = nu s₀ (d g) y q + ρ g (nu s₀ (d k) (g⁻¹ • y) (g⁻¹ • q)) - nu s₀ (d (g * k)) y q := DFunLike.congr_fun (DFunLike.congr_fun (ec g k) y) q
    have b : c g k q = v g q + ρ g (v k (g⁻¹ • q)) - v (g * k) q := DFunLike.congr_fun (cv g k) q
    simp only [d1, map_sub, Prod.smul_mk, Pi.zero_apply]
    linear_combination (norm := abel) b - a
  · rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, show z g y = ∑ q, nu s₀ (d g) y q + r g from hr g y]
    change _ = r g + ∑ q, v g q + _; abel
end ProPGrothendieck.SO.D
