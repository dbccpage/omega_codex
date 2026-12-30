import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.IrreducibleScalarExtension
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

structure IsExt {E E' : PField p} (X : Dom E) (X' : Dom E') (j : X →+* X') : Prop where
  le : E ≤ E'
  loc : IsLocalHom j
  lin : ∀ (a : IntegerSubring₂ E) (a' : IntegerSubring₂ E'), a.1 = a'.1 → j (algebraMap _ X a) = algebraMap _ X' a'
  up : ∀ b : X.Pt, ∃ b' : X'.Pt, b'.f.comp j = b.f
  gen : ∀ t : X', t ∈ Algebra.adjoin (IntegerSubring₂ E') (Set.range j)

theorem exists_ext {E E' : PField p} (le : E ≤ E') (fd : FiniteDimensional ℚ_[p] E') (X : Dom E) (geo : GeomIrr X) :
    ∃ (X' : Dom E') (j : X →+* X'), IsExt X X' j := by
  classical
  have := fd
  let ev : X →+* (X.Pt → PadicAlgCl p) := RingHom.pi fun b => b.f
  let con : IntegerSubring₂ E' →+* (X.Pt → PadicAlgCl p) := RingHom.pi fun _ => (IntegerSubring₂ E').subtype
  let _ : Algebra X (X.Pt → PadicAlgCl p) := ev.toAlgebra
  have inj : Function.Injective ev := (injective_iff_map_eq_zero ev).2 fun a h => Dom.dense X a fun b _ => congrFun h b
  have hz := DomainFamilyAlgebra.finite_padicInt_integers E'
  obtain ⟨G, hG⟩ : ∃ G : Finset (IntegerSubring₂ E'), letI := (DomainFamilyAlgebra.zp E').toAlgebra; Submodule.span ℤ_[p] (G : Set (IntegerSubring₂ E')) = ⊤ := by
    let _ := (DomainFamilyAlgebra.zp E').toAlgebra
    have : Module.Finite ℤ_[p] (IntegerSubring₂ E') := hz
    exact this.fg_top
  let A : Subalgebra X (X.Pt → PadicAlgCl p) := Algebra.adjoin X (con '' (G : Set (IntegerSubring₂ E')))
  have memx (a : X) : ev a ∈ A := A.algebraMap_mem a
  have memz (r : ℤ_[p]) : con (DomainFamilyAlgebra.zp E' r) ∈ A := by
    convert memx (algebraMap _ X (DomainFamilyAlgebra.zp E r)) using 1
    funext b; change _ = b.f _; rw [b.lin]; rfl
  have memc (a : IntegerSubring₂ E') : con a ∈ A := by
    let _ := (DomainFamilyAlgebra.zp E').toAlgebra
    have m : a ∈ Submodule.span ℤ_[p] (G : Set (IntegerSubring₂ E')) := hG ▸ trivial
    induction m using Submodule.span_induction with
    | mem x h => exact Algebra.subset_adjoin ⟨x, h, rfl⟩
    | zero => rw [map_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
    | smul r x _ hx => rw [Algebra.smul_def, map_mul]; exact A.mul_mem (memz r) hx
  have bd (t : A) (b : X.Pt) : ‖(t : X.Pt → PadicAlgCl p) b‖ ≤ 1 ∧ True := by
    refine ⟨?_, trivial⟩
    obtain ⟨t, ht⟩ := t
    induction ht using Algebra.adjoin_induction with
    | mem x h => obtain ⟨g, -, rfl⟩ := h; exact g.2.2
    | algebraMap r => exact b.le r
    | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | mul x y _ _ hx hy => exact (norm_mul _ _).trans_le (mul_le_one₀ hx (norm_nonneg _) hy)
  have lift (t : A) : ∃ c : PadicAlgCl p ⊗[IntegerSubring₂ E] X, ∀ b : X.Pt, bar b c = (t : X.Pt → PadicAlgCl p) b := by
    obtain ⟨t, ht⟩ := t
    induction ht using Algebra.adjoin_induction with
    | mem x h => obtain ⟨g, -, rfl⟩ := h; exact ⟨g.1 ⊗ₜ 1, fun b => by simp [bar, ptAlg, con]⟩
    | algebraMap r => exact ⟨1 ⊗ₜ r, fun b => by simp [bar, ptAlg]; rfl⟩
    | add x y _ _ hx hy => obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy; exact ⟨c + d, fun b => by rw [map_add, hc, hd]; rfl⟩
    | mul x y _ _ hx hy => obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy; exact ⟨c * d, fun b => by rw [map_mul, hc, hd]; rfl⟩
  have nc : NoZeroDivisors A := ⟨fun {x y} h => by
    obtain ⟨c, hc⟩ := lift x
    obtain ⟨d, hd⟩ := lift y
    refine (geo c d fun b => by rw [hc, hd]; exact congrFun (congrArg Subtype.val h) b).imp
      (fun z => Subtype.ext (funext fun b => (hc b).symm.trans (z b)))
      (fun z => Subtype.ext (funext fun b => (hd b).symm.trans (z b)))⟩
  let j : X →+* A := algebraMap X A
  have jinj : Function.Injective j := fun a b h => inj (congrArg Subtype.val h)
  have : Nontrivial A := jinj.nontrivial
  have dA : IsDomain A := NoZeroDivisors.to_isDomain A
  have int : ∀ x ∈ con '' (G : Set (IntegerSubring₂ E')), IsIntegral X x := by
    rintro _ ⟨g, -, rfl⟩
    let _ := (DomainFamilyAlgebra.zp E').toAlgebra
    have : Module.Finite ℤ_[p] (IntegerSubring₂ E') := hz
    obtain ⟨q, m, e⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) g
    refine ⟨q.map ((algebraMap _ X).comp (DomainFamilyAlgebra.zp E)), m.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← map_zero con, ← e, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun r => funext fun b => ?_
    exact b.lin _
  have fA : j.Finite := by
    refine RingHom.finite_algebraMap.2 ⟨?_⟩
    exact (Submodule.fg_top _).2 (fg_adjoin_of_finite ((G.finite_toSet).image con) int)
  have cnl := CA.isCNL_of_finite_of_isDomain j fA
  have locj : IsLocalHom j := fA.to_isIntegral.isLocalHom jinj
  let cA : IntegerSubring₂ E' →+* A := con.codRestrict A memc
  let algA : Algebra (IntegerSubring₂ E') A := cA.toAlgebra
  have pt : Nonempty X.Pt := by
    by_contra h
    exact one_ne_zero (Dom.dense X (1 : X) fun b _ => (h ⟨b⟩).elim)
  have locA : IsLocalHom (algebraMap (IntegerSubring₂ E') A) := ⟨fun a u => by
    by_contra h
    obtain ⟨v, hv⟩ := u.exists_right_inv
    obtain ⟨b⟩ := pt
    have e : a.1 * (v : X.Pt → PadicAlgCl p) b = 1 := congrFun (congrArg Subtype.val hv) b
    have := congrArg norm e
    rw [norm_mul, norm_one] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (DomainFamilyAlgebra.not_isUnit.1 h) (bd v b).1).ne this⟩
  let X' : Dom E' :=
    { R := A, dom := dA, char := charZero_of_injective_ringHom jinj, cnl := cnl, alg := algA, loc := locA,
      fin := DomainFamilyAlgebra.finite_res j fA, fd := fd }
  refine ⟨X', j, le, locj, fun a a' e => Subtype.ext (funext fun b => (b.lin a).trans e), fun b => ?_, ?_⟩
  · let f : A →+* PadicAlgCl p := (Pi.evalRingHom (fun _ : X.Pt => PadicAlgCl p) b).comp A.val.toRingHom
    obtain ⟨b', e⟩ := Dom.exists_pt X' f fun a => rfl
    exact ⟨b', RingHom.ext fun x => congrArg (fun g : A →+* PadicAlgCl p => g (j x)) e⟩
  · rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x h => obtain ⟨g, -, rfl⟩ := h; exact Subalgebra.algebraMap_mem _ g
    | algebraMap r => exact Algebra.subset_adjoin ⟨r, rfl⟩
    | add x y hx' hy' hx hy => exact add_mem hx hy
    | mul x y hx' hy' hx hy => exact mul_mem hx hy

variable {E E' : PField p} {X : Dom E} {X' : Dom E'} {j : X →+* X'}

theorem IsExt.down (h : IsExt X X' j) (b' : X'.Pt) : ∃ b : X.Pt, b'.f.comp j = b.f :=
  (Dom.exists_pt X (b'.f.comp j) fun a => by
    rw [RingHom.comp_apply, h.lin a ⟨a.1, h.le a.2.1, a.2.2⟩ rfl, b'.lin]).imp fun _ e => e.symm

theorem IsExt.lift (h : IsExt X X' j) (t : X') :
    ∃ c : PadicAlgCl p ⊗[IntegerSubring₂ E] X, ∀ (b' : X'.Pt) (b : X.Pt), b'.f.comp j = b.f → bar b c = b'.f t := by
  induction h.gen t using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1 ⊗ₜ a, fun b' b e => by simp [bar, ptAlg, ← e]⟩
  | algebraMap r => exact ⟨r.1 ⊗ₜ 1, fun b' b e => by simp [bar, ptAlg, b'.lin]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, fun b' b e => by rw [map_add, map_add, hc b' b e, hd b' b e]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
    exact ⟨c * d, fun b' b e => by rw [map_mul, map_mul, hc b' b e, hd b' b e]⟩

theorem IsExt.geo (h : IsExt X X' j) (geo : GeomIrr X) : GeomIrr X' := by
  have key (c' : PadicAlgCl p ⊗[IntegerSubring₂ E'] X') : ∃ c : PadicAlgCl p ⊗[IntegerSubring₂ E] X,
      ∀ (b' : X'.Pt) (b : X.Pt), b'.f.comp j = b.f → bar b c = bar b' c' := by
    induction c' using TensorProduct.induction_on with
    | zero => exact ⟨0, fun b' b _ => by rw [map_zero, map_zero]⟩
    | tmul q t =>
      obtain ⟨c, hc⟩ := h.lift t
      exact ⟨q • c, fun b' b e => by rw [map_smul, hc b' b e]; simp [bar, ptAlg]; exact Or.inl rfl⟩
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, fun b' b e => by rw [map_add, map_add, hc b' b e, hd b' b e]⟩
  intro c' d' hcd
  obtain ⟨c, hc⟩ := key c'
  obtain ⟨d, hd⟩ := key d'
  refine (geo c d fun b => ?_).imp (fun z b' => ?_) fun z b' => ?_
  · obtain ⟨b', e⟩ := h.up b
    rw [hc b' b e, hd b' b e, hcd]
  · obtain ⟨b, e⟩ := h.down b'
    rw [← hc b' b e, z]
  · obtain ⟨b, e⟩ := h.down b'
    rw [← hd b' b e, z]

theorem IsExt.comp (h : IsExt X X' j) {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ}
    {ρ : 𝒦.fixingSubgroup → Mat n X} (hX : IsComp 𝒦 m X ρ) : IsComp 𝒦 m X' fun s => (ρ s).map j where
  lift := hX.lift.map j h.loc
  crys b' := by
    obtain ⟨b, e⟩ := h.down b'
    rw [pt_map ρ j b' b e]
    exact hX.crys b
  geo := h.geo hX.geo
  gen := by
    intro t
    induction h.gen t using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      intro k
      obtain ⟨q, hq, hk⟩ := hX.gen a k
      refine ⟨j q, ?_, ?_⟩
      · clear hk
        induction hq using Algebra.adjoin_induction with
        | mem c hc => obtain ⟨s, i, l, rfl⟩ := hc; exact Algebra.subset_adjoin ⟨s, i, l, rfl⟩
        | algebraMap r => rw [h.lin r ⟨r.1, h.le r.2.1, r.2.2⟩ rfl]; exact Subalgebra.algebraMap_mem _ _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
      · rw [← map_sub]
        have := h.loc
        exact Ideal.pow_right_mono (map_maximalIdeal_le j) k (Ideal.map_pow j _ k ▸ Ideal.mem_map_of_mem j hk)
    | algebraMap r => exact fun k => ⟨_, Subalgebra.algebraMap_mem _ r, by simp⟩
    | add x y _ _ hx hy =>
      intro k
      obtain ⟨a, ha, ha'⟩ := hx k; obtain ⟨b, hb, hb'⟩ := hy k
      exact ⟨a + b, add_mem ha hb, by rw [add_sub_add_comm]; exact add_mem ha' hb'⟩
    | mul x y _ _ hx hy =>
      intro k
      obtain ⟨a, ha, ha'⟩ := hx k; obtain ⟨b, hb, hb'⟩ := hy k
      exact ⟨a * b, mul_mem ha hb, by rw [show x * y - a * b = x * (y - b) + (x - a) * b by ring]; exact add_mem (Ideal.mul_mem_left _ _ hb') (Ideal.mul_mem_right _ _ ha')⟩
  max E'' le' B ρ' hρ' hc := by
    rintro ⟨b₀, x', e⟩ b
    obtain ⟨x, ex⟩ := h.down x'
    obtain ⟨y, ey⟩ := hX.max E'' (h.le.trans le') B ρ' hρ' hc ⟨b₀, x, by rw [e, pt_map ρ j x' x ex]⟩ b
    obtain ⟨y', ey'⟩ := h.up y
    exact ⟨y', by rw [ey, pt_map ρ j y' y ey']⟩

theorem twoPow_sup {M L : PField p} (h : TwoPow M L) (K : PField p) [FiniteDimensional ℚ_[p] K] [Normal ℚ_[p] K] :
    TwoPow (K ⊔ M) (K ⊔ L) := by
  obtain ⟨hle, fL, k, hk⟩ := h
  have fM : FiniteDimensional ℚ_[p] M := Module.Finite.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective
  refine ⟨sup_le_sup_left hle K, IntermediateField.finiteDimensional_sup _ _, ?_⟩
  simp only [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_sup] at hk ⊢
  have : K.fixingSubgroup.Normal := by rw [← IntermediateField.restrictNormalHom_ker K]; infer_instance
  have hn : K.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
  have ha : M.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
  have hab : L.fixingSubgroup ≤ M.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hle
  generalize K.fixingSubgroup = n at *
  generalize M.fixingSubgroup = a at *
  generalize L.fixingSubgroup = b at *
  have e : b.relIndex a = 2 ^ k := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha)
    ((Subgroup.relIndex_mul_index hab).trans hk)
  have e₁ : (n ⊓ b).relIndex (n ⊓ a) * (n ⊓ a).relIndex a = (n ⊓ b).relIndex b * b.relIndex a :=
    (Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_left n hab) inf_le_right).trans
      (Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right hab).symm
  rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right, e] at e₁
  obtain ⟨s, hs⟩ : n.relIndex b ∣ n.relIndex a := by
    have := Subgroup.relIndex_dvd_index_of_normal (n.subgroupOf a) (b.subgroupOf a)
    rwa [Subgroup.relIndex_subgroupOf hab] at this
  have ht : n.relIndex b ≠ 0 := fun z =>
    hn (zero_dvd_iff.1 (z ▸ Subgroup.relIndex_dvd_index_of_normal n b))
  have e₂ : (n ⊓ b).relIndex (n ⊓ a) * s = 2 ^ k := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht) ?_
    rw [← e₁, hs]; ring
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro s e₂ : _ ∣ 2 ^ k)
  exact ⟨i, by rw [← hi]; exact (Subgroup.relIndex_mul_index (inf_le_inf_left n hab)).symm⟩

theorem IsExt.va (h : IsExt X X' j) (hN : ∃ N : PField p, FiniteDimensional ℚ_[p] N ∧ Normal ℚ_[p] N ∧ E' = N ⊔ E)
    {C : Const p} {𝒦 : PField p} {w : ℕ} {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X}
    (hX : ContainsCompanionCrystallineReps C 𝒦 w ρ) : ContainsCompanionCrystallineReps C 𝒦 w fun s => (ρ s).map j := by
  intro E'' a fd hle hdeg c₁ c₂ c₃ β hβ
  obtain ⟨x, ⟨L, hL, hx⟩, hr⟩ := hX E'' a fd hle hdeg c₁ c₂ c₃ β hβ
  obtain ⟨N, fN, nN, eN⟩ := hN
  obtain ⟨x', e⟩ := h.up x
  refine ⟨x', ⟨N ⊔ L, ?_, fun t => ?_⟩, by rw [pt_map ρ j x' x e]; exact hr⟩
  · rw [eN, sup_assoc]; exact twoPow_sup hL N
  induction h.gen t using Algebra.adjoin_induction with
  | mem c hc => obtain ⟨a, rfl⟩ := hc; exact (le_sup_right : L ≤ N ⊔ L) (show x'.f.comp j a ∈ _ by rw [e]; exact hx a)
  | algebraMap r =>
    rw [x'.lin]; exact (sup_le le_sup_left ((le_sup_left.trans hL.1).trans le_sup_right) : N ⊔ E ≤ N ⊔ L) (eN.le r.2.1)
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

theorem IsExt.frob (h : IsExt X X' j) {C : Const p} {𝒦 : PField p} {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X}
    {P : Polynomial X} {k : ℕ} (hP : FrobPoly C 𝒦 ρ P k) : FrobPoly C 𝒦 (fun s => (ρ s).map j) (P.map j) k := by
  refine ⟨hP.1.map j, (hP.1.natDegree_map j).trans hP.2.1, fun x' => ?_⟩
  obtain ⟨x, e⟩ := h.down x'
  obtain ⟨α, hα, eP⟩ := hP.2.2 x
  exact ⟨α, by rw [pt_map ρ j x' x e]; exact hα, by rw [Polynomial.map_map, e]; exact eP⟩

end ArtinAllFieldsProofs.IrreducibleScalarExtension
