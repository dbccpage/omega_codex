import Gln.GaussianModel.ArthurParameters.Chow.DirectImage02
import Gln.GaussianModel.ArthurParameters.Trace.Limit.FunctionField

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open CategoryTheory Limit IntermediateField
variable {k L : Type} [Field k] [Field L] [Algebra k L] {X Y : Variety k} [X.Projective] [Y.Projective]

theorem div_mem_field (v : X.Coords L) {g a b} (p : a ∈ X.deg g) (q : b ∈ X.deg g) : v.eval a / v.eval b ∈ field v := by
  by_cases z : v.eval b = 0
  exacts [by simp [z], ⟨g, a, p, b, q, z, rfl⟩]

theorem exists_rescale (v : X.Coords L) : ∃ χ : AddChar X.G L, ∀ {g a}, a ∈ X.deg g → χ g * v.eval a ∈ field v := by
  have : Module.Finite ℤ X.G := Module.Finite.iff_addGroup_fg.2 inferInstance
  let b := Module.finBasis ℤ X.G
  choose r p nr np deg using fun i => exists_forms_deg v.pt (b i)
  have nr (i) := mt (v.mem_pt (r i).mem).2 (nr i)
  have np (i) := mt (v.mem_pt (p i).mem).2 (np i)
  let u := b.constr ℤ fun i => Additive.ofMul (Units.mk0 (v.eval (p i).val / v.eval (r i).val) (div_ne_zero (np i) (nr i)))
  refine ⟨⟨fun g => (u g).toMul.1, by simp, by simp⟩, fun {g a} m => ?_⟩
  obtain ⟨r, p, d, n, e⟩ : ∃ r p : X.Form, r.deg = p.deg + g ∧ v.eval r.val ≠ 0 ∧ (u g).toMul.1 = v.eval p.val / v.eval r.val := by
    have : g ∈ AddSubgroup.closure (range b) := by rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq]; trivial
    clear m
    induction this using AddSubgroup.closure_induction with
    | mem g m => obtain ⟨i, rfl⟩ := m; exact ⟨r i, p i, deg i, nr i, by simp only [u, b.constr_basis]; rfl⟩
    | zero => exact ⟨1, 1, by simp⟩
    | add _ _ _ _ A B =>
      obtain ⟨⟨r, p, d, n, e⟩, r', p', d', n', e'⟩ := And.intro A B
      exact ⟨r * r', p * p', by simp only [Form.deg_mul, d, d']; abel, by simp [n, n', e, e', mul_div_mul_comm]⟩
    | neg g _ A =>
      obtain ⟨r, p, d, n, e⟩ := A
      exact ⟨p, r, by simp [d], (div_ne_zero_iff.1 (e ▸ Units.ne_zero _)).1, by simp [e]⟩
  simpa [e, div_mul_eq_mul_div] using div_mem_field v (X.mul_mem p.mem m d.symm) r.mem

theorem exists_toField (v : X.Coords L) : ∃ φ : X.A →ₐ[k] field v, (∀ {g a}, a ∈ X.deg g → (φ a = 0 ↔ a ∈ v.pt.ideal)) ∧
    ∀ z, ∃ g, ∃ a ∈ X.deg g, ∃ b ∈ X.deg g, φ b ≠ 0 ∧ φ a / φ b = z := by
  obtain ⟨χ, h⟩ := exists_rescale v
  have ne (g) := (χ.val_isUnit g).ne_zero
  let φ : X.A →ₐ[k] field v := (scale v.eval χ).codRestrict (field v).toSubalgebra fun a =>
    X.O.induction (fun g a m => scale_apply v.eval χ m ▸ h m) (fun a b p q => map_add (scale v.eval χ) a b ▸ add_mem p q) a
  have val {g a} (m : a ∈ X.deg g) : (φ a).1 = χ g * v.eval a := scale_apply v.eval χ m
  exact ⟨φ, fun m => by simp [Subtype.ext_iff, val m, ne, v.mem_pt m], fun ⟨z, g, a, p, b, q, n, e⟩ =>
    ⟨g, a, p, b, q, by simp [Subtype.ext_iff, val q, ne, n], Subtype.ext (by simp [val p, val q, mul_div_mul_left _ _ (ne g), e])⟩⟩

theorem fg_field (v : X.Coords L) : (field v).FG := by
  classical
  obtain ⟨φ, -, h⟩ := exists_toField v
  obtain ⟨s, top⟩ := (inferInstance : Algebra.FiniteType k X.A)
  refine ⟨s.image (φ ·), le_antisymm (adjoin_le_iff.2 (by simp [subset_def])) fun z m => ?_⟩
  have this (a) : (φ a).1 ∈ adjoin k (s.image (φ ·|>.1) : Set L) := (Algebra.adjoin_le (S := (adjoin k (s.image (φ ·|>.1) : Set L)).toSubalgebra.comap ((field v).val.comp φ))
    fun a m => subset_adjoin k _ (Finset.mem_image_of_mem (φ ·|>.1) m)) (top.ge (Algebra.mem_top (x := a)))
  obtain ⟨-, a, -, b, -, -, e⟩ := h ⟨z, m⟩
  exact mem_of_eq_of_mem congr($e.1).symm (div_mem (this a) (this b))

theorem trdeg_field (v : X.Coords L) : Algebra.trdeg k (field v) = v.pt.dim := by
  obtain ⟨φ, zero, frac⟩ := exists_toField v
  obtain ⟨_, _⟩ := exists_linearOrder X.G
  let T := AddMonoidAlgebra (field v) X.G
  let o : X.A →ₐ[k] T := scale ((IsScalarTower.toAlgHom k _ T).comp φ) ⟨(.single · 1), rfl, by simp [T, AddMonoidAlgebra.single_mul_single]⟩
  have val {g b} (m : b ∈ X.deg g) : o b = .single g (φ b) := by simp [o, T, scale_apply _ _ m, AddMonoidAlgebra.single_mul_single]
  have co (b g) : (o b).coeff g = φ (X.O.proj g b) := by
    induction b using X.O.induction with
    | mem h b m => simp [val m, X.O.proj_eq_ite m, Finsupp.single_apply, apply_ite φ]
    | add _ _ p q => simp [T, ← p, ← q]
  have ker (b) : o b = 0 ↔ b ∈ v.pt.ideal := ⟨fun e => X.O.mem_of_proj_mem fun g => (zero (X.O.proj_mem g b)).1 (by rw [← co, e]; rfl),
    fun m => le_of_forms (J := RingHom.ker o) (fun s m => by simp [T, val s.mem, (zero s.mem).2 m]) m⟩
  let i := Ideal.Quotient.liftₐ _ o fun b => (ker b).2
  algebraize [i.toRingHom]
  have : FaithfulSMul (X.A ⧸ v.pt.ideal) T := (faithfulSMul_iff_algebraMap_injective ..).2 <| (injective_iff_map_eq_zero _).2 <|
    Ideal.Quotient.mk_surjective.forall.2 fun b e => Ideal.Quotient.eq_zero_iff_mem.2 ((ker b).1 e)
  have alg (b) : IsAlgebraic (X.A ⧸ v.pt.ideal) (o b) := isAlgebraic_algebraMap (A := T) (Ideal.Quotient.mk v.pt.ideal b)
  have : Algebra.IsAlgebraic (X.A ⧸ v.pt.ideal) T := ⟨fun z => by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact isAlgebraic_zero
    | add _ _ a b => exact a.add b
    | single g c =>
      obtain ⟨r, p, nr, np, d⟩ := exists_forms_deg v.pt g
      obtain ⟨h, a, A, b, B, n, e⟩ := frac (c * φ p.val / φ r.val)
      rw [div_eq_div_iff n (mt (zero r.mem).1 nr)] at e
      refine (alg (p.val * b)).of_mul (by simp [T, val B, val p.mem, n, mt (zero p.mem).1 np]) ?_
      convert alg (a * r.val) using 1
      simp only [map_mul, val A, val B, val p.mem, val r.mem, T, AddMonoidAlgebra.single_mul_single, e, d]
      congr 1; abel; ring⟩
  have A := trdeg_add_eq k (X.A ⧸ v.pt.ideal) (A := T)
  rw [← trdeg_add_eq k (field v) (A := T), trdeg_eq_zero (R := X.A ⧸ v.pt.ideal), add_zero, Dim.trdeg_eq, v.pt.coheight_eq_dim_and_transcendenceDegree_eq.2, Dim.trdeg_torus, Nat.cast_add] at A
  exact ((Cardinal.add_nat_inj _).1 A).symm

variable (f : Map Y X) [f.Linear] (v : Y.Coords L)

theorem field_map_le : field (v.map f) ≤ field v := fun _ ⟨_, _, a, _, b, h⟩ => ⟨_, _, f.map_mem a, _, f.map_mem b, h⟩

theorem exists_value : ∃ ε : Y.H 0 v.pt.sheaf →+ L, (∀ (a : Y.A) c, ε (a • c) = v.eval a * ε c) ∧ ∀ a, ε (Y.toH _ (Submodule.mkQ _ a)) = v.eval a := by
  let := v.eval.toRingHom.toAlgebra
  obtain ⟨s, irr, n⟩ := v.pt.exists_form
  let e := LinearEquiv.ofBijective _ (toH_bijective_of_chart (M := L) (Ideal.le_radical irr) (mulLeft_bijective₀ _ (mt (v.mem_pt s.mem).2 n)))
  let i : v.pt.sheaf →ₗ[Y.A] L := Submodule.liftQ _ (Algebra.linearMap Y.A L) ((v.mem_zeros (I := v.pt.ideal)).1 (le_refl v.pt.ideal))
  exact ⟨(e.symm.1 ∘ₗ Y.mapH 0 i).toAddMonoidHom, map_smul (e.symm.1 ∘ₗ Y.mapH 0 i), fun a => e.symm_apply_eq.2 rfl⟩

theorem mult_eq_finrank (w : X.Coords L) (M : X.Mod) (N : Submodule (field w) L) [Module.Finite (field w) N] (ε : M →+ L)
    (smul : ∀ (a : X.A) m, ε (a • m) = w.eval a * ε m) (inj : ∀ {g m}, m ∈ M.deg g → ε m = 0 → m = 0)
    (mem : ∀ (b : X.Form), ∀ m ∈ M.deg b.deg, ε m / w.eval b.val ∈ N)
    (surj : ∀ z ∈ N, ∃ b : X.Form, w.eval b.val ≠ 0 ∧ ∃ m ∈ M.deg b.deg, ε m = z * w.eval b.val) : w.pt.mult M = Module.finrank (field w) N := by
  have := Module.Free.of_divisionRing (field w) N
  let z := Module.finBasis (field w) N
  choose b nb m deg val using fun i => surj (z i) (z i).2
  let V (i) := w.pt.sheaf.twist (-(b i).deg)
  let l : Mod.pi V →ₗ[X.A] M := ∑ i, Submodule.liftQ w.pt.ideal (.toSpanSingleton X.A M (m i))
    (le_of_forms fun s h => inj (M.smul_mem s.mem (deg i)) (by simp [smul, (w.mem_pt s.mem).1 h])) ∘ₗ .proj i
  have app (a : _ → X.A) : l (fun i => Submodule.mkQ w.pt.ideal (a i)) = ∑ i, a i • m i := LinearMap.sum_apply ..
  have up {g c} (h : c ∈ (Mod.pi V).deg g) : ∃ a : _ → X.A, (∀ i, a i ∈ X.deg (g + -(b i).deg)) ∧ c = fun i => Submodule.mkQ w.pt.ideal (a i) := by
    choose a p q using fun i => h i trivial
    exact ⟨a, p, (funext q).symm⟩
  let φ : Mod.pi V ⟶ M := ⟨l, fun h => by obtain ⟨a, p, rfl⟩ := up h; exact app a ▸ sum_mem fun i _ => M.smul_mem' (p i) (deg i)⟩
  have rank := (Point.isAdditive_mult (x := w.pt) (S := Ici w.pt) fun y => not_lt_of_ge (a := w.pt) (b := y)).pi (V := V) fun _ => w.pt.over.on.twist _
  refine .trans (Point.mult_of_isoOn (S := {w.pt}) (f := φ.hom) (fun x h => ⟨Mod.injOn_of_deg φ ?_ x h, Mod.surjOn_of_deg φ ?_ x h⟩) rfl).symm
    (Int.ofNat_inj.1 (rank.trans ((Finset.sum_congr rfl fun _ _ => congrArg Nat.cast w.pt.mult_sheaf).trans (by simp))))
  · rintro _ rfl g c h e
    obtain ⟨⟨a, p, rfl⟩, χ, mem⟩ := And.intro (up h) (exists_rescale w)
    have := Fintype.linearIndependent_iff.1 z.linearIndependent (fun i => ⟨_, mem (X.mul_mem (l := g) (p i) (b i).mem)⟩) <| Subtype.ext <| by
      have := congr(χ g * ε $((app a).symm.trans e))
      simp only [map_sum, smul, val, Finset.mul_sum, map_zero, mul_zero] at this
      exact (Submodule.coe_sum ..).trans ((Finset.sum_congr rfl fun i _ => by simp [IntermediateField.smul_def]; ring).trans this)
    refine ⟨1, w.pt.ideal.one_notMem, (one_smul ..).trans (funext fun i => (Submodule.Quotient.mk_eq_zero _).2 ((w.mem_pt (p i)).2 ?_))⟩
    simpa [nb, (χ.val_isUnit g).ne_zero] using congr($(this i).1)
  rintro _ rfl g c h
  obtain ⟨r, p, nr, np, d⟩ := exists_forms_deg w.pt g
  have key (y : N) : ∃ b : X.Form, w.eval b.val ≠ 0 ∧ ∃ m ∈ M.deg b.deg, m ∈ l.range ∧ ε m = y * w.eval b.val := by
    induction z.mem_span y using Submodule.span_induction with
    | mem y h => obtain ⟨i, rfl⟩ := h; exact ⟨b i, nb i, m i, deg i, ⟨_, (app (Pi.single i 1)).trans (by simp [Pi.single_apply])⟩, val i⟩
    | zero => exact ⟨1, by simp, 0, by simp⟩
    | add _ _ _ _ A B =>
      obtain ⟨⟨a, n, u, p, i, e⟩, b, n', v, q, j, e'⟩ := And.intro A B
      exact ⟨a * b, by simp [n, n'], b.val • u + a.val • v, add_mem (M.smul_mem' b.mem p (add_comm ..)) (M.smul_mem a.mem q),
        add_mem (l.range.smul_mem _ i) (l.range.smul_mem _ j), by simp [smul, e, e']; ring⟩
    | smul c _ _ A =>
      obtain ⟨⟨a, n, u, p, i, e⟩, g, s, ds, t, dt, n', e'⟩ := And.intro A c.2
      exact ⟨⟨g, t, dt⟩ * a, by simp [n, n'], s • u, M.smul_mem ds p, l.range.smul_mem _ i, by simp [smul, e, IntermediateField.smul_def, ← e']; field_simp⟩
  have pc := M.smul_mem' p.mem h d.symm
  obtain ⟨s, n, u, du, i, e⟩ := key ⟨_, mem r _ pc⟩
  have := inj (sub_mem (M.smul_mem s.mem pc) (M.smul_mem' r.mem du (add_comm ..))) (by
    have := mt (w.mem_pt r.mem).2 nr
    simp only [map_sub, smul, e]; field_simp; ring)
  exact ⟨_, w.pt.isPrime.mul_notMem (mt (w.mem_pt s.mem).1 n) np, by rw [mul_smul, sub_eq_zero.1 this]; exact l.range.smul_mem _ i⟩

theorem push_field [IsAlgClosed k] : push f.pt (.single v.pt 1) = .single (v.map f).pt (relfinrank (field (v.map f)) (field v)) := by
  let N := extendScalars (field_map_le f v)
  have : FaithfulSMul (field (v.map f)) N := (faithfulSMul_iff_algebraMap_injective ..).2 (RingHom.injective _)
  have td : Algebra.IsAlgebraic (field (v.map f)) N ↔ (f.pt v.pt).dim = v.pt.dim := by
    have := (trdeg_add_eq k (field (v.map f)) (A := N)).trans (trdeg_field v)
    rw [trdeg_field, v.pt_map, add_comm] at this
    rw [← trdeg_eq_zero_iff, ← Cardinal.add_nat_inj (f.pt v.pt).dim, this, zero_add, Nat.cast_inj, eq_comm]
  obtain ⟨n, ne, e⟩ := direct_single f v.pt
  rw [push_pt, e, Finsupp.smul_single_one, v.pt_map, relfinrank_eq_finrank_of_le (field_map_le f v)]
  congr 1
  by_cases dim : (f.pt v.pt).dim = v.pt.dim
  swap; rw [not_not.1 (mt ne.1 dim), Module.finrank_of_not_finite fun _ => dim (td.1 inferInstance)]
  have : Module.Finite (field (v.map f)) N := by
    have := td.2 dim
    have : Algebra.EssFiniteType k N := essFiniteType_iff.2 (fg_field v)
    have := Algebra.EssFiniteType.of_comp k (field (v.map f)) N
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  have e := congr($e (f.pt v.pt))
  rw [direct_eq, cycle_apply (push_H_on f (sheaf_on (x := v.pt) isUpperSet_upTo (le_refl v.pt.dim)) (mapsTo_upTo f) 0)] at e
  simp only [dim, ↓reduceIte, Finsupp.smul_single_one, Finsupp.single_eq_same] at e
  rw [← e, ← v.pt_map, Nat.cast_inj]
  obtain ⟨ε, smul, val⟩ := exists_value v
  obtain ⟨s, irr, ns⟩ := v.pt.exists_form
  have ns' := mt (v.mem_pt s.mem).2 ns
  have : Module.Finite (field (v.map f)) N.toSubalgebra.toSubmodule := this
  refine mult_eq_finrank (v.map f) _ N.toSubalgebra.toSubmodule (ε.comp (f.fromPush (v.pt.sheaf.H 0)).toAddMonoidHom)
    (fun a m => (congrArg ε (map_smulₛₗ (f.fromPush (v.pt.sheaf.H 0)) a m)).trans (smul ..)) (fun {g m} h z => ?_) (fun b m h => ?_) ?_
  · obtain ⟨j, _, ⟨a, d, rfl⟩, e⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (Ideal.le_radical irr) (f.fromPush_mem h)
    have z : Submodule.mkQ v.pt.ideal a = 0 := (Submodule.Quotient.mk_eq_zero _).2 <| (v.mem_pt d).2 <|
      (val a).symm.trans ((congrArg ε e).trans ((smul ..).trans (mul_eq_zero_of_right _ z)))
    refine f.push_eq h (zero_mem _) ((ShortExact.of_exact (X := Y) (smul_injective (mt (v.pt.isPrime.mem_of_pow_mem j) ns))
      (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)).injective ?_)
    rw [mapH_lsmul, map_zero, map_zero]
    exact e.symm.trans ((congrArg (Y.toH _) z).trans (map_zero _))
  · obtain ⟨j, _, ⟨a, d, rfl⟩, e⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (Ideal.le_radical irr) (f.fromPush_mem h)
    have := div_mem_field v d (Y.mul_mem (Y.pow_mem s.mem j) (f.map_mem b.mem))
    rwa [(val a).symm.trans ((congrArg ε e).trans (smul ..)), map_mul, mul_div_mul_left _ _ (by simp [ns'])] at this
  rintro _ ⟨g, a, da, p, dp, np, rfl⟩
  let u := v.pt.sheaf.mul ⟨g, p, dp⟩
  have no := mt (v.mem_pt dp).1 np
  have o := push_H_on f (T := {f.pt v.pt}ᶜ) (coker_on_Ioi (s := ⟨g, p, dp⟩) v.pt.over.on no) (fun y l e => ne_of_gt (a := y) l ((f.dim_pt_eq_iff).1 dim y (le_of_lt l) e)) 0
  let c := f.toPush ((v.pt.sheaf.twist g).H 0) 0 ⟨_, (v.pt.sheaf.twist g).toH.map_mem (m := Submodule.mkQ _ a) ⟨a, by simpa, rfl⟩⟩
  obtain ⟨b, nb, z⟩ := (Mod.notMem_supp _).1 (fun h => o.2 h rfl) (f.pushMap (Mod.mapH (Mod.toQuot _ u.hom.range) 0) c)
  have E : Y.ShortExact u.hom (Mod.toQuot _ u.hom.range).hom := .of_exact (smul_injective no) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  obtain ⟨m, d, e⟩ := Mod.exists_preimage (f.pushMap (Mod.mapH u 0)) (Mod.smul_mem' _ (m := c) b.mem (f.toPush_mem ..) (add_zero _))
    ((f.pushMap_exact (u := Mod.mapH u 0) (v := Mod.mapH (Mod.toQuot _ u.hom.range) 0) (E.exact₂ 0) _).1 ((map_smul ..).trans z))
  refine ⟨b, mt ((v.map f).mem_pt b.mem).2 (by rwa [v.pt_map]), m, d, ?_⟩
  have e := congr(ε (f.fromPush ((v.pt.sheaf.twist g).H 0) $e))
  rw [f.fromPush_pushMap, map_smulₛₗ, f.fromPush_toPush] at e
  have e := ((smul ..).symm.trans (congrArg ε (mapH_lsmul p (f.fromPush (v.pt.sheaf.H 0) m)).symm)).trans (e.trans ((smul ..).trans (congrArg _ (val a))))
  rw [div_mul_eq_mul_div, eq_div_iff np, mul_comm, mul_comm (v.eval a)]
  exact e

end ArthurParameters.Chow
