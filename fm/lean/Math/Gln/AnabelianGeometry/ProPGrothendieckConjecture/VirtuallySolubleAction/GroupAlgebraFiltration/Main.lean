import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Unipotent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.ClassUpToUnit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MagnusGroupProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck.SecondMomentDistributions Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_conj_of_mul_single_eq_single_mul {G : Type} [Group G] [Finite G] (hG : IsPGroup p G) {x y : G} {u : MonoidAlgebra (ZMod p) G} (a : MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 u = 1)
    (e : u * .single y 1 = .single x 1 * u) : ∃ g, y = g * x * g⁻¹ := by
  have := Fintype.ofFinite G
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  let σ : Equiv.Perm G := Equiv.mulLeft x⁻¹ * Equiv.mulRight y
  have s : σ ^ p ^ n = 1 := by
    rw [Commute.mul_pow (Equiv.ext fun g => by simp [mul_assoc]), Equiv.pow_mulLeft, Equiv.pow_mulRight, ← hn, pow_card_eq_one', pow_card_eq_one']
    simp
  have i : ∀ g, u.coeff (σ g) = u.coeff g := fun g => by simpa [σ] using (congrArg (fun z => z.coeff (g * y)) e).symm
  obtain ⟨v, hv⟩ : ∃ v, ¬ p ∣ Fintype.card {g // u.coeff g = v} := by
    by_contra! o
    rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_fiberwise _ u.coeff, Finset.sum_eq_zero fun v _ => ?_] at a
    · exact zero_ne_one a
    rw [Finset.sum_congr rfl (g := fun _ => v) fun g m => by simpa using m, Finset.sum_const, ← Fintype.card_subtype, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).2 (o v), zero_mul]
  obtain ⟨⟨g, _⟩, hg⟩ := Equiv.Perm.exists_fixed_point_of_prime hv (n := n) (σ := σ.subtypePerm fun g => by rw [i]) (by
    rw [Equiv.Perm.subtypePerm_pow]
    exact Equiv.ext fun g => Subtype.ext (DFunLike.congr_fun s g.1))
  have : x⁻¹ * (g * y) = g := congrArg Subtype.val hg
  exact ⟨g⁻¹, by rw [inv_mul_eq_iff_eq_mul] at this; rw [inv_inv, mul_assoc, ← this, inv_mul_cancel_left]⟩
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
omit [IsTopologicalGroup V] in
theorem fn_lin (Y : Multiplicative ℤ_[p] →ₜ* V) {O : Subgroup V} {l : V → ℤ_[p]} (h : IsZeroExtendedHom O l) {n : ℕ} (m : Y (ofAdd n) ∈ O) {t : ℤ_[p]} (m' : Y (ofAdd t) ∈ O) :
    n * l (Y (ofAdd t)) = t * l (Y (ofAdd n)) := by
  have c : Continuous fun s : ℤ_[p] => Y (ofAdd (s * n)) := (map_continuous Y).comp (continuous_ofAdd.comp (continuous_id.mul continuous_const))
  rw [← additive_on_subgroup_map_pow₄ h m', ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm (n : ℤ_[p])]
  refine PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => l (Y (ofAdd (s * n))) = s * l (Y (ofAdd n))) t (isClosed_eq (h.1.comp c) (by fun_prop)) fun s => ?_
  rw [← additive_on_subgroup_map_pow₄ h m, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
variable [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
omit [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] in
theorem fn_lift {g : ℕ} {a b : Fin g → V} (sf : IsProPSurfaceGroup p a b) {ψ : V →* Multiplicative (ZMod p)} (lc : IsLocallyConstant ψ) {x : V} (n : ψ x ≠ 1) : ∃ l : V → ℤ_[p], IsZeroExtendedHom ⊤ l ∧ IsUnit (l x) := by
  obtain ⟨L, cL, l1, l2⟩ := FinitelyGeneratedFields.et_ex sf (fun i => ((ψ (a i)).toAdd.val : ℕ)) fun i => ((ψ (b i)).toAdd.val : ℕ)
  let r : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative
  have er : ∀ z, (r z).toAdd = PadicInt.toZMod z.toAdd := fun _ => rfl
  have e : r.comp L = ψ := FinitelyGeneratedFields.et_uniq sf (IsPGroup.of_card (n := 1) (by simp)) _ _
    ((HyperbolicCurves.gr_lc.comp_continuous (continuous_toAdd.comp cL)).comp Multiplicative.ofAdd) lc
    (funext fun i => Multiplicative.toAdd.injective (by simp [er, l1])) (funext fun i => Multiplicative.toAdd.injective (by simp [er, l2]))
  refine ⟨fun y => (L y).toAdd, ⟨continuous_toAdd.comp cL, by simp, by simp⟩, by_contra fun o => n ?_⟩
  rw [← e]
  exact (PadicInt.ker_toZMod (p := p)).ge o
theorem fn_core (wa : TruncatedGroupRingExists) (cl : ConjugateOfRationallyConjugate) (tg : TangentOfKeepsLine) (xp : TangentIntegration₂) (p2 : p ≠ 2) (pp : ProP p V) {g : ℕ} {z : Fin g ⊕ Fin g → V} (sf : IsProPSurfaceGroup p (z ∘ .inl) (z ∘ .inr)) (X : Multiplicative ℤ_[p] →ₜ* V)
    {k : MulAut V} {l : V → ℤ_[p]} (ck : Continuous k) (hk : ∀ f : V → ZMod p, IsZeroExtendedHom ⊤ f → f ∘ k = f) (hl : IsZeroExtendedHom ⊤ l) (u : IsUnit (l (X (ofAdd 1)))) (kl : PowerKeepsLine X k) :
    ∃ q b, k (X (ofAdd 1)) = q * X b * q⁻¹ := by
  have K : IsClosed (Set.range fun w : V × Multiplicative ℤ_[p] => w.1 * X w.2 * w.1⁻¹) := (isCompact_range (by have := map_continuous X; fun_prop)).isClosed
  by_contra n
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (K.isOpen_compl.preimage (continuous_const_mul (k (X (ofAdd 1)))))
    (by rintro ⟨w, o⟩; exact n ⟨w.1, w.2, by simpa using o.symm⟩)
  have := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  obtain ⟨e, he⟩ := pp M.toSubgroup M.isOpen inferInstance
  have hG : IsPGroup p (V ⧸ M.toSubgroup) := .of_card he
  obtain ⟨c, hc⟩ := MarkedLine.exists_prod_single_sub_one_eq_zero_of_isPGroup p _ hG
  obtain ⟨A, _, _, ι, au⟩ := wa p V g z p2 pp sf c
  obtain ⟨b, m, n, n1, n2⟩ := xp p V g z p2 pp sf A c ι X au k l ck hk hl u (tg p V g z p2 pp sf A c ι X au k l ck hk hl u kl)
  obtain ⟨w, w1, w2⟩ := cl p V g z p2 pp sf A c ι X au _ _ l m n hl (by
    have := fn_lin X hl (n := 1) trivial (t := b) trivial
    rw [Nat.cast_one, one_mul] at this
    exact this ▸ b.isUnit.mul u) n1 n2
  let _ : Algebra ℤ_[p] (ZMod p) := (PadicInt.toZMod (p := p)).toAlgebra
  have : Finite (MonoidAlgebra (ZMod p) (V ⧸ M.toSubgroup)) := Module.finite_of_finite (ZMod p)
  let j := (MonoidAlgebra.of (ZMod p) _).comp (QuotientGroup.mk' M.toSubgroup)
  obtain ⟨f, hf⟩ := au.2.1 _ j ⟨inferInstance, fun n => ((isLocallyConstant_quotient_mk_of_isOpen₆ M.isOpen).comp (MonoidAlgebra.of (ZMod p) _)) {y | ∃ z, y - 1 = p ^ n • z}, fun s o => by
    simpa [List.map_map, Function.comp_def, j] using hc (s.map (QuotientGroup.mk' M.toSubgroup)) (by simpa using o)⟩
  have hf := congrFun hf
  simp only [Function.comp] at hf
  let ε := ((MonoidAlgebra.lift (ZMod p) (ZMod p) (V ⧸ M.toSubgroup) 1).restrictScalars ℤ_[p]).comp f
  have a : ε (w - 1) = 0 := (Submodule.span_le (p := LinearMap.ker ε.toLinearMap)).2 (by rintro _ ⟨q, rfl⟩; simp [ε, hf, j]) w1
  rw [map_sub, map_one, sub_eq_zero] at a
  obtain ⟨q, hq⟩ := exists_conj_of_mul_single_eq_single_mul hG (u := f w) (x := (X (ofAdd b.1) : V)) (y := (k (X (ofAdd 1)) : V)) a (by
    have := congrArg f w2
    rwa [map_mul, map_mul, hf, hf] at this)
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  exact hM (QuotientGroup.eq.1 (hq.trans rfl : _ = ((q * X (ofAdd b.1) * q⁻¹ : V) : V ⧸ M.toSubgroup))) ⟨(q, _), (mul_inv_cancel_left ..).symm⟩
omit [T2Space V] in
theorem fn_kl {g : ℕ} {a b : Fin g → V} (pp : ProP p V) (sf : IsProPSurfaceGroup p a b) {P : Subgroup (MulAut V)} (cP : ∀ k ∈ P, Continuous k) {U : Subgroup V} (oU : IsOpen (U : Set V)) (X : Multiplicative ℤ_[p] →ₜ* U)
    (nd : HoldsForPowersOnAllLayers p P (X (ofAdd 1) : V)) {k : MulAut V} (m : k ∈ P) {κ : MulAut U} (e : ∀ y, (κ y : V) = k y) : PowerKeepsLine X κ := fun O o t mt => by
  have e' : ∀ (i : ℕ) y, ((κ ^ i) y : V) = (k ^ i) y := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro y; rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ih, e]
  obtain ⟨N, le, cr⟩ := exists_characteristic_le_of_isProPSurfaceGroup pp sf (O.map U.subtype) (oU.isOpenMap_subtype_val _ o)
  have := normal_of_cr₂ cr
  have := N.quotient_finite_of_isOpen cr.1
  have n0 : N.index ≠ 0 := N.index_ne_zero_of_finite
  have mO : ∀ y : U, y.1 ∈ N → y ∈ O := fun y h => (Subgroup.mem_map_iff_mem U.subtype_injective).1 (le h)
  have xn := N.pow_index_mem (X (ofAdd 1) : V)
  obtain ⟨P', lP, i, h⟩ := nd.2 N _ cr xn
  obtain ⟨e1, e0, -, m1, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero i m
  obtain ⟨d, d0, hd⟩ : ∃ d ≠ 0, (X t : V)⁻¹ * ((k ^ e1) ^ d) (X t) ∈ N := by
    obtain ⟨i, j, ij, q⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun i : ℕ => (((k ^ e1) ^ i) (X t) : V ⧸ N)) (fun _ => Set.mem_univ _) Set.finite_univ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt ij
    have := cr.2 _ (cP _ (inv_mem (pow_mem (pow_mem m e1) i))) _ (QuotientGroup.eq.1 q)
    refine ⟨d + 1, d.succ_ne_zero, ?_⟩
    rwa [add_assoc, pow_add, map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply_self, MulAut.inv_apply_self] at this
  have m2 := pow_mem m1 d
  rw [← pow_mul] at hd m2
  refine ⟨e1 * d, mul_ne_zero e0.ne' d0, fun l l' hl hl' => ?_⟩
  have e2 := e' (e1 * d)
  generalize κ ^ (e1 * d) = σ, k ^ (e1 * d) = s at *
  have m3 : σ (X t) ∈ O := (O.mul_mem_cancel_left (inv_mem mt)).1 (mO _ (by rw [← e2] at hd; exact hd))
  have xe : (X (ofAdd (N.index : ℤ_[p])) : V) = (X (ofAdd 1) : V) ^ N.index := by rw [← Subgroup.coe_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  rw [← xe] at xn h
  have xs : (σ (X (ofAdd (N.index : ℤ_[p]))) : V) ∈ N := e2 _ ▸ cr.2 s (cP _ (lP m2)) _ xn
  have R : ∀ l : U → ℤ_[p], IsZeroExtendedHom O l → ∃ L : V → ℤ_[p], IsZeroExtendedHom N L ∧ ∀ y : U, y.1 ∈ N → L y = l y := fun l hl => by
    have lU : N ≤ U := le.trans (Subgroup.map_subtype_le _)
    obtain ⟨L, a, b⟩ := exists_extension_of_continuous_additive cr.1 (m := fun y => l (Subgroup.inclusion lU y)) (hl.1.comp (continuous_subtype_val.subtype_mk _)) fun x y => by
      rw [map_mul, hl.2.2 _ (mO _ x.2) _ (mO _ y.2)]
    exact ⟨L, a, fun y n => b ⟨y, n⟩⟩
  obtain ⟨L, a1, a2⟩ := R l hl
  obtain ⟨L', b1, b2⟩ := R l' hl'
  have q := (h s m2).2 L L' a1 b1
  rw [← e2, a2 _ xn, a2 _ xs, b2 _ xn, b2 _ xs] at q
  let Y : Multiplicative ℤ_[p] →ₜ* U := .comp ⟨σ.toMonoidHom, continuous_induced_rng.2 (((cP _ (lP m2)).comp continuous_subtype_val).congr fun y => (e2 y).symm)⟩ X
  have c1 := fn_lin X hl (mO _ xn) (t := t.toAdd) mt
  have c2 := fn_lin X hl' (mO _ xn) (t := t.toAdd) mt
  have c3 : _ * l (σ (X t)) = _ * l (σ (X _)) := fn_lin Y hl (mO _ xs) (t := t.toAdd) m3
  have c4 : _ * l' (σ (X t)) = _ * l' (σ (X _)) := fn_lin Y hl' (mO _ xs) (t := t.toAdd) m3
  have n1 : (N.index : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0
  rw [ofAdd_toAdd] at c1 c2
  refine ⟨m3, mul_left_cancel₀ (mul_ne_zero n1 n1) ?_⟩
  rw [mul_mul_mul_comm, c1, c4, mul_mul_mul_comm (N.index : ℤ_[p]), c3, c2]
  linear_combination t.toAdd ^ 2 * q
omit [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] in
theorem fn_l (pp : ProP p V) {x : V} {O U : Subgroup V} [O.Normal] (oO : IsOpen (O : Set V)) (n : x ∉ O) (e : U = Subgroup.zpowers x ⊔ O) (mx : x ∈ U) {g : ℕ} {a b : Fin g → U} (sf : IsProPSurfaceGroup p a b) :
    ∃ l : U → ℤ_[p], IsZeroExtendedHom ⊤ l ∧ IsUnit (l ⟨x, mx⟩) := by
  obtain ⟨r, i⟩ := pp O oO inferInstance
  have : O.FiniteIndex := ⟨i ▸ pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨φ, -, f⟩ := HyperbolicCurves.gr_char (isPGroup_quotient_subgroupOf i U) (K := ⊥) fun o => n ((QuotientGroup.eq_one_iff (N := O.subgroupOf U) ⟨x, mx⟩).1 (o.ge trivial))
  let ψ := φ.comp (QuotientGroup.mk' (O.subgroupOf U))
  refine fn_lift sf (ψ := ψ) ((isLocallyConstant_quotient_mk_of_isOpen₆ (O := O.subgroupOf U) (oO.preimage continuous_subtype_val)).comp φ) fun o => f (eq_top_iff.2 fun q _ => ?_)
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  have : U ≤ ψ.ker.map U.subtype := e.le.trans (sup_le (Subgroup.zpowers_le.2 ⟨_, o, rfl⟩)
    fun y m => ⟨⟨y, e.ge (Subgroup.mem_sup_right m)⟩, (congrArg φ ((QuotientGroup.eq_one_iff _).2 m)).trans φ.map_one, rfl⟩)
  exact (Subgroup.mem_map_iff_mem (K := ψ.ker) U.subtype_injective).1 (this q.2)
omit [T2Space V] in
theorem fn_op (pp : ProP p V) {g : ℕ} {a b : Fin g → V} (sf : IsProPSurfaceGroup p a b) : IsOpen {y | ∀ f : V → ZMod p, IsZeroExtendedHom ⊤ f → f y = 0} := by
  have fin : {f : V → ZMod p | IsZeroExtendedHom ⊤ f}.Finite := Set.Finite.of_injOn (f := fun f => f ∘ Sum.elim a b) (Set.mapsTo_univ _ _) (fun f m f' m' e =>
    funext (SurfaceGroupOuterActions.M.mk_dense pp sf ((MonoidHom.mk' (fun y => ofAdd (f y)) fun y y' => m.2.2 y trivial y' trivial).eqLocus (.mk' (fun y => ofAdd (f' y)) fun y y' => m'.2.2 y trivial y' trivial))
      (show IsClosed {y | f y = f' y} from isClosed_eq m.1 m'.1) (congrFun e))) Set.finite_univ
  simp only [Set.ofPred_forall]
  exact fin.isOpen_biInter fun f m => (isOpen_discrete {0}).preimage m.1
omit [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] in
theorem fn_cl (X : Multiplicative ℤ_[p] →* V) (c : Continuous X) (q : V) (s) : q * X s * q⁻¹ ∈ (Subgroup.zpowers (q * X (ofAdd 1) * q⁻¹)).topologicalClosure := by
  rw [← ofAdd_toAdd s]
  refine PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => q * X (ofAdd s) * q⁻¹ ∈ (Subgroup.zpowers (q * X (ofAdd 1) * q⁻¹)).topologicalClosure) s.toAdd
    ((Subgroup.isClosed_topologicalClosure _).preimage ((continuous_const.mul (c.comp continuous_ofAdd)).mul continuous_const)) fun n => Subgroup.le_topologicalClosure _ ?_
  rw [← nsmul_one n, ofAdd_nsmul, map_pow, ← conj_pow]
  exact Subgroup.npow_mem_zpowers ..
theorem fn_of (wa : TruncatedGroupRingExists) (cl : ConjugateOfRationallyConjugate) (tg : TangentOfKeepsLine) (xp : TangentIntegration₂) : ProPGrothendieck.VirtuallySolubleAction.FiniteOrbitOfAllLayers := by
  intro p hp Q _ _ _ _ _ _ g a b G p2 pp sf cG hG P _ cP x nd
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x)) nd.1.symm
  obtain ⟨U, eU⟩ : ∃ U, U = Subgroup.zpowers x ⊔ O.toSubgroup := ⟨_, rfl⟩
  have oU : IsOpen (U : Set Q) := Subgroup.isOpen_mono (le_sup_right.trans eU.ge) O.isOpen
  have mx : x ∈ U := eU.ge (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have pU := IR.proP_of_isOpen_subgroup₅ pp oU
  obtain ⟨h, z, χ, -, sU, -⟩ := IR.universalStatement_holds p Q g a b G p2 pp sf cG hG U oU
  obtain ⟨w, cw, hw, -⟩ := MarkedLine.padicPowers_holds₄ p U (exists_index_openSubgroup_eq_pow_of_proP hp.out pU)
  obtain ⟨X, cX, x1, -⟩ := (hw ⟨x, mx⟩ 1 _).2 rfl
  obtain ⟨l, hl, u⟩ := fn_l pp O.isOpen (fun m => hO m rfl) eU mx sU
  obtain rfl : (X (ofAdd 1) : Q) = x := congrArg Subtype.val x1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oU.isOpenMap_subtype_val _ (fn_op (V := U) pU sU))
    ⟨1, fun f m => by simpa using m.2.2 1 trivial 1 trivial, rfl⟩
  refine ⟨N.toOpenSubgroup, fun k m c => ?_⟩
  choose y y1 y2 using fun q => hN (c q)
  have kU : ∀ q, k q ∈ U ↔ q ∈ U := fun q => by rw [← U.mul_mem_cancel_right (y q).2, y2, mul_inv_cancel_left]
  obtain ⟨κ, e⟩ : ∃ κ : MulAut U, ∀ q, (κ q : Q) = k q := ⟨⟨⟨fun q => ⟨k q, (kU _).2 q.2⟩, fun q => ⟨k.symm q, (kU _).1 (by rw [k.apply_symm_apply]; exact q.2)⟩,
    fun q => Subtype.ext (k.symm_apply_apply q), fun q => Subtype.ext (k.apply_symm_apply q)⟩, fun q r => Subtype.ext (map_mul k q.1 r.1)⟩, fun _ => rfl⟩
  obtain ⟨q, s, o⟩ := fn_core wa cl tg xp p2 pU sU ⟨X, cX⟩ (k := κ) (continuous_induced_rng.2 (((cP k m).comp continuous_subtype_val).congr fun q => (e q).symm)) (fun f hf => funext fun q => by
    have := hf.2.2 (κ q) trivial (y q) trivial
    rw [show κ q * y q = q from Subtype.ext (by rw [Subgroup.coe_mul, e, y2, mul_inv_cancel_left]), y1 q f hf, add_zero] at this
    exact this.symm) hl u (fn_kl pp sf cP oU ⟨X, cX⟩ nd m e)
  refine ⟨q, ?_⟩
  rw [← e, show κ (X (ofAdd 1)) = q * X s * q⁻¹ from o]
  exact fn_cl (U.subtype.comp X) (continuous_subtype_val.comp cX) q s
end ProPGrothendieck.VirtuallySolubleAction
