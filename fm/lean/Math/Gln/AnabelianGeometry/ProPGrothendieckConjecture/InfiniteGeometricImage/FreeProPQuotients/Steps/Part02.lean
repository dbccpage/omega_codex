import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Steps.Part01

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Filter Function
open scoped Classical
variable {p n : ℕ} {B M : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup M] {ρ : Representation ℤ B M} {F : Subgroup B} [Fintype (B ⧸ F)]
def nm (a : B ⧸ F → Option (Fin n)) (y : Sc F) : Sc F := ⟨fun q => if a q = none then q.out else y.1 q, fun q => by dsimp only; split_ifs; exacts [q.out_eq, y.2 q]⟩
variable (F n) in
def FixedCosetSectionCell (m : ℕ) := {c : (B ⧸ F → Option (Fin n)) × Sc F // sz c.1 = m ∧ nm c.1 c.2 = c.2}
def ce {m} (a : B ⧸ F → Option (Fin n)) (h : sz a = m) (y : Sc F) : FixedCosetSectionCell n F m := ⟨(a, nm a y), h, Subtype.ext (funext fun q => by simp only [nm]; split_ifs <;> rfl)⟩
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem size_comp_smul (b : B) (a : B ⧸ F → Option (Fin n)) : sz (fun q => a (b • q)) = sz a := Finset.card_equiv (toPerm b) (by simp)
omit [TopologicalSpace B] [IsTopologicalGroup B] [Fintype (B ⧸ F)] in
theorem normalize_smul_normalize (b : B) (a : B ⧸ F → Option (Fin n)) (y) : nm (fun q => a (b⁻¹ • q)) (b • nm a y) = nm (fun q => a (b⁻¹ • q)) (b • y) := Subtype.ext (funext fun q => by
  change ite _ _ (b * ite _ _ _) = ite _ _ (b * _); split_ifs <;> rfl)
instance (m) : MulAction B (FixedCosetSectionCell n F m) where
  smul b c := ce (fun q => c.1.1 (b⁻¹ • q)) ((size_comp_smul _ _).trans c.2.1) (b • c.1.2)
  one_smul c := Subtype.ext (show (fun q => c.1.1 (1⁻¹ • q), nm (fun q => c.1.1 (1⁻¹ • q)) (1 • c.1.2)) = _ by simp [c.2.2])
  mul_smul a b c := Subtype.ext (show (fun q => c.1.1 ((a * b)⁻¹ • q), nm (fun q => c.1.1 ((a * b)⁻¹ • q)) ((a * b) • c.1.2)) = (fun q => c.1.1 (b⁻¹ • a⁻¹ • q), nm (fun q => c.1.1 (b⁻¹ • a⁻¹ • q)) (a • nm (fun q => c.1.1 (b⁻¹ • q)) (b • c.1.2))) by
    rw [normalize_smul_normalize a fun q => c.1.1 (b⁻¹ • q)]; simp [mul_smul])
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem finite_of_mul_eq_or_smul_ne [F.Normal] (A : Subgroup B) (q : B ⧸ F) (y : B ⧸ F → B) (h : ∀ b ∈ A, b * y (b⁻¹ • q) = y q ∨ b⁻¹ • q ≠ q) : Finite A := .of_injective ((QuotientGroup.mk' F).comp A.subtype) ((injective_iff_map_eq_one _).2 fun b o => by
  have : (b : B)⁻¹ • q = q := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    exact show ((b : B) : B ⧸ F)⁻¹ * t = t by rw [show ((b : B) : B ⧸ F) = 1 from o]; simp
  simpa [this] using h b b.2)
attribute [local irreducible] dd
omit [Fintype (B ⧸ F)] in
theorem productOfTrees_of (fz : FZ) : ProductOfTrees := by
  intro p _ B _ _ _ t pr de F o nF fr
  have := F.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (B ⧸ F)
  have : DiscreteTopology (B ⧸ F) := QuotientGroup.discreteTopology o
  have : CompactSpace (Sc F) := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [Set.setOf_forall]; exact isClosed_iInter fun q => isClosed_eq (QuotientGroup.continuous_mk.comp (continuous_apply q)) continuous_const : IsClosed {y : B ⧸ F → B | ∀ q, (y q : B ⧸ F) = q}))
  obtain ⟨n, x, dx, -, -, -, H⟩ := property_of_open_subgroup fz pr de o fr
  refine ⟨Sc F, _, ‹_›, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟨Quotient.out, Quotient.out_eq⟩⟩, fun y => finite_of_mul_eq_or_smul_ne _ 1 y.1 fun b m => .inl (congrFun (congrArg Subtype.val m) 1), fun M _ ρ h ac z lz cz => ?_⟩
  suffices ∀ m (z : B → LocallyConstant (Sc F) M), IsLocallyConstant z → (∀ g k, z g + fn (Sc F) ρ g (z k) - z (g * k) ∈ cs (Sc F) M) → (∀ a g, m < sz a → dd (M := M) x a (z g) = 0) →
      ∃ w : LocallyConstant (Sc F) M, ∀ g y y', (z g - (fn (Sc F) ρ g w - w)) y = (z g - (fn (Sc F) ρ g w - w)) y' by
    obtain ⟨w, hw⟩ := this _ (cu lz) (isLocallyConstant_curry₃ lz) (fun g k => ⟨_, LocallyConstant.ext (cz g k ⟨Quotient.out, Quotient.out_eq⟩)⟩) fun a g l => absurd (Finset.card_le_univ _) l.not_ge
    exact ⟨w, w.2, hw⟩
  have nx : ∀ {m f a}, sz a = m → (∀ a, m < sz a → dd (M := M) x a f = 0) → ∀ y, dd (M := M) x a f (nm a y) = dd (M := M) x a f y := fun {m f a} e k y => coset_system_induction x dx (Finset.univ.filter (a · = none)) (fun q l j => by
    have l := (Finset.mem_filter.1 l).2
    have u : update (update a q (some j)) q none = a := by rw [update_idem, ← l, update_eq_self]
    have := k (update a q (some j)) (by rw [sz_up (q := q) (by simp), u]; omega)
    rwa [(productOperator_update (M := M) x _ q).1, u, update_self] at this) _ _ fun q l => if_neg (by simpa using l)
  let : TopologicalSpace (Option (Fin n)) := ⊥
  have : DiscreteTopology (Option (Fin n)) := ⟨rfl⟩
  have cn : Continuous fun c : (B ⧸ F → Option (Fin n)) × Sc F => nm c.1 c.2 := continuous_prod_of_discrete_left.2 fun a => Continuous.subtype_mk (continuous_pi fun q => by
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
    let : TopologicalSpace (FixedCosetSectionCell n F (m + 1)) := instTopologicalSpaceSubtype
    have : T2Space (FixedCosetSectionCell n F (m + 1)) := inferInstanceAs (T2Space (Subtype _))
    have : TotallyDisconnectedSpace (FixedCosetSectionCell n F (m + 1)) := Subtype.totallyDisconnectedSpace
    have : CompactSpace (FixedCosetSectionCell n F (m + 1)) := isCompact_iff_compactSpace.1 (((isClosed_discrete {a | sz a = m + 1}).preimage continuous_fst).inter (isClosed_eq cn continuous_snd)).isCompact
    have cv : Continuous fun a : B × FixedCosetSectionCell n F (m + 1) => a.2.1 := continuous_subtype_val.comp continuous_snd
    have ca := continuous_pi (continuous_apply_inv_smul continuous_fst cv.fst)
    have : ContinuousSMul B (FixedCosetSectionCell n F (m + 1)) := ⟨(ca.prodMk (cn.comp (ca.prodMk (continuous_fst.smul cv.snd)))).subtype_mk _⟩
    have ex : ∀ a : B ⧸ F → Option (Fin n), m + 1 ≤ sz a → ∃ q j, a q = some j := fun a e => by
      obtain ⟨q, l⟩ := Finset.card_pos.1 (m.succ_pos.trans_le e)
      exact ⟨q, Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 l).2⟩
    have lZ : IsLocallyConstant (fun g (c : FixedCosetSectionCell n F (m + 1)) => dd (M := M) x c.1.1 (z g) c.1.2).uncurry :=
      (isLocallyConstant_uncurry (z := fun a : B × FixedCosetSectionCell n F (m + 1) => dd (M := M) x a.2.1.1 (z a.1)) (IsLocallyConstant.comp₂ (f := fun a : B × FixedCosetSectionCell n F (m + 1) => a.2.1.1) (g := fun a => z a.1) ((IsLocallyConstant.iff_continuous _).2 cv.fst)
        (lz.comp_continuous continuous_fst) fun a f => dd (M := M) x a f)).comp_continuous (f := fun a : B × FixedCosetSectionCell n F (m + 1) => (a, a.2.1.2)) (continuous_id.prodMk cv.snd)
    have cZ : d1 ρ (fun g (c : FixedCosetSectionCell n F (m + 1)) => dd (M := M) x c.1.1 (z g) c.1.2) = 0 := by
      ext g l c
      obtain ⟨r, hr⟩ := cz g l
      obtain ⟨q, j, e⟩ := ex _ c.2.1.ge
      have := DFunLike.congr_fun (congrArg (dd (M := M) x c.1.1) hr) c.1.2
      rw [map_sub, map_add, productOperator_smul, (productOperator_update (M := M) x _ q).2, e, Module.End.mul_apply, show ee (M := M) x q (some j) (LocallyConstant.constₗ ℤ r) = 0 from sub_self _, map_zero, ← e, ← (productOperator_update (M := M) x _ q).2] at this
      have e2 := nx ((size_comp_smul g⁻¹⁻¹ _).trans c.2.1) (k · l) (g⁻¹ • c.1.2)
      change dd (M := M) x c.1.1 (z g) c.1.2 + ρ g (dd (M := M) x (fun q => c.1.1 (g⁻¹⁻¹ • q)) (z l) (nm (fun q => c.1.1 (g⁻¹⁻¹ • q)) (g⁻¹ • c.1.2))) - dd (M := M) x c.1.1 (z (g * l)) c.1.2 = 0
      rw [e2]; exact this.symm
    obtain ⟨w, lw, ew⟩ := lo_core h lZ cZ fun c => by
      obtain ⟨q, j, e⟩ := ex _ c.2.1.ge
      refine (ac _ (fun g => dd (M := M) x c.1.1 (z g) c.1.2) (finite_of_mul_eq_or_smul_ne _ q c.1.2.1 fun b l => or_iff_not_imp_right.2 fun s => ?_) ⟨lZ.comp_continuous (continuous_subtype_val.prodMk continuous_const), fun g a l _ => ?_⟩ fun _ _ => trivial).imp fun _ o => o.2
      · exact (if_neg (show ¬ c.1.1 (b⁻¹ • q) = none by rw [not_not.1 s, e]; simp)).symm.trans (congrArg (fun c : FixedCosetSectionCell n F (m + 1) => c.1.2.1 q) l)
      · have := sub_eq_zero.1 (congrFun (congrFun (congrFun cZ g) l) c)
        rw [show g⁻¹ • c = c from inv_mem a] at this; exact this.symm
    choose f f1 f2 using fun a : {a // sz a = m + 1} => exists_productOperator_solution x dx (fun f => (h.fn f).2) (fun τ s => (H _ τ s).1) a.1
      ⟨fun y => w (ce a.1 a.2 y), lw.comp_continuous ((continuous_const.prodMk (cn.comp (continuous_const.prodMk continuous_id))).subtype_mk _)⟩
    have f3 : ∀ a a', m + 1 ≤ sz a' → a' ≠ a.1 → dd (M := M) x a' (f a) = 0 := fun a a' l e => by
      obtain ⟨r, i, u, v⟩ : ∃ r i, a' r = some i ∧ a.1 r ≠ some i := by
        by_contra! c
        have := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter (a' · ≠ none)) (t := Finset.univ.filter (a.1 · ≠ none)) (fun r => by cases u : a' r; exacts [by simp [u], by simp [c r _ u]]) (a.2.trans_le l)
        refine e (funext fun r => ?_)
        cases u : a' r
        exacts [by simpa [u, eq_comm] using Finset.ext_iff.1 this r, (c r _ u).symm]
      rw [(productOperator_update (M := M) x _ r).2, Module.End.mul_apply, u, f2 a r i (fun s => LocallyConstant.ext fun y => sub_eq_zero.2 (congrArg w (Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun q => ?_)))))) v, map_zero]
      by_cases c : q = r <;> simp [ce, nm, rt, c, s]
    have f4 : ∀ a (e : sz a = m + 1) y, dd (M := M) x a (∑ a, f a) y = w (ce a e y) := fun a e y => by
      rw [map_sum, Finset.sum_eq_single ⟨a, e⟩ (fun b _ s => f3 b a e.ge fun u => s (Subtype.ext u.symm)) (by simp)]; exact DFunLike.congr_fun (f1 ⟨a, e⟩) y
    have f5 : ∀ a, m + 1 < sz a → dd (M := M) x a (∑ a, f a) = 0 := fun a e => by rw [map_sum]; exact Finset.sum_eq_zero fun b _ => f3 b a e.le fun u => by rw [u, b.2] at e; omega
    generalize ∑ a, f a = W at f4 f5
    obtain ⟨v, hv⟩ := ih (fun g => z g - (fn (Sc F) ρ g W - W)) (lz.sub ((h.fn.lc continuous_id (.const W)).sub (.const W))) (fun g l => by convert cz g l using 1; simp only [map_sub, map_mul, Module.End.mul_apply]; abel) fun a g l => by
      rw [map_sub, map_sub, productOperator_smul]
      rcases (Nat.succ_le_of_lt l).eq_or_lt with e | e
      · ext y
        change dd (M := M) x a (z g) y - (ρ g (dd (M := M) x _ W _) - dd (M := M) x a W y) = 0
        rw [← nx e.symm (k · g), f4 _ ((size_comp_smul _ _).trans e.symm), f4 _ e.symm, sub_eq_zero]
        exact (congrFun (congrFun ew g) (ce a e.symm y)).trans (congrArg (fun c => ρ g (w c) - w (ce a e.symm y)) (Subtype.ext (Prod.ext rfl (normalize_smul_normalize g⁻¹ a y))))
      · rw [k a g e, f5 a e, f5 _ (by rwa [size_comp_smul])]; simp
    exact ⟨W + v, fun g => by convert hv g using 4 <;> (rw [map_add]; abel)⟩
end ProPGrothendieck.SO.V
