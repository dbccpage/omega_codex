import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.TermwiseIntegration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.PullbackOfForms
noncomputable section
open Filter Topology
open MvPolynomial (eval)
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {I J : Type} {N : Set (I → ℂ_[p])} {δ : ℝ} {s : Finset I} {ω η : Form ℂ_[p] I} {k : ℤ}
namespace AnalyticGerms₂
open Form (fn ofExt dX dFn d coeff deg)
open CylinderFunction (pd)

def forms (A : Subalgebra ℂ_[p] ((I → ℂ_[p]) → ℂ_[p])) : Subalgebra ℂ_[p] (Form ℂ_[p] I) := Algebra.adjoin _ (fn '' {F | ⇑F ∈ A} ∪ .range ofExt)

section
variable {A : Subalgebra ℂ_[p] ((I → ℂ_[p]) → ℂ_[p])} {l : Filter (I → ℂ_[p])}
theorem gen_mem {F : CylinderFunction ℂ_[p] I} (h : ⇑F ∈ A) (e) : fn F * ofExt e ∈ forms A :=
  mul_mem (Algebra.subset_adjoin (.inl ⟨F, h, rfl⟩)) (Algebra.subset_adjoin (.inr ⟨e, rfl⟩))

theorem mem_forms : ω ∈ forms A ↔ ∀ c, ⇑(coeff c ω) ∈ A := by
  refine ⟨fun h => ?_, fun h => form_ind (⇑· ∈ A) ω h (fun _ e h => gen_mem h e) fun _ _ => add_mem⟩
  have gen {F : CylinderFunction ℂ_[p] I} (h : ⇑F ∈ A) (e c) : ⇑(coeff c (fn F * ofExt e)) ∈ A := by rw [coeff_gen]; exact A.smul_mem h _
  have ext (e c) : ⇑(coeff c (ofExt e)) ∈ A := by simpa only [map_one, one_mul] using gen (F := 1) A.one_mem e c
  induction h using Algebra.adjoin_induction with
  | algebraMap c => exact ofExt.commutes (A := Ext ℂ_[p] I) c ▸ ext _
  | mem _ h =>
    obtain ⟨F, h, rfl⟩ | ⟨e, rfl⟩ := h
    exacts [by simpa only [map_one, mul_one] using gen h 1, ext e]
  | add _ _ _ _ a b => intro c; rw [map_add]; exact A.add_mem (a c) (b c)
  | mul x y _ _ a b =>
    refine fun c => form_ind (⇑· ∈ A) x a (fun F e h => ?_) fun _ _ a b => by rw [add_mul, map_add]; exact A.add_mem a b
    exact Set.mem_of_eq_of_mem (funext fun u => by simp [coeff_apply, ← Algebra.smul_def]) (A.mul_mem h (b (c ∘ₗ .mulLeft _ e)))

theorem forms_germs : ω ∈ forms (germs l) ↔ ∀ᶠ N in l.smallSets, ω ∈ forms (alg N) :=
  ⟨fun h => form_ind (⇑· ∈ germs l) ω (mem_forms.1 h) (fun _ e h => Eventually.mono h fun _ h => gen_mem h e)
    fun _ _ a b => (Eventually.and a b).mono fun _ h => add_mem h.1 h.2, fun h => mem_forms.2 fun c => h.mono fun _ h => mem_forms.1 h c⟩

theorem null_iff : (∀ᶠ u in l, val u ω = 0) ↔ ∀ c, ∀ᶠ u in l, coeff c ω u = 0 :=
  ⟨fun h c => h.mono fun _ h => val_eq_zero.1 h c, fun h => form_ind (fun F => ∀ᶠ u in l, F u = 0) ω h (fun _ _ h => h.mono fun _ h => by simp [h])
    fun _ _ a b => (Eventually.and a b).mono fun _ h => by simp [h]⟩

structure IsClosedGerm (l : Filter (I → ℂ_[p])) (k : ℤ) (ω : Form ℂ_[p] I) : Prop where
  degree : ω ∈ deg k
  an : ω ∈ forms (germs l)
  closed : ∀ᶠ u in l, val u (d ω) = 0

def IsExactGerm (l : Filter (I → ℂ_[p])) (k : ℤ) (ω : Form ℂ_[p] I) : Prop := ∃ η ∈ deg (k - 1), η ∈ forms (germs l) ∧ ∀ᶠ u in l, val u ω = val u (d η)

theorem IsExactGerm.add : IsExactGerm l k ω → IsExactGerm l k η → IsExactGerm l k (ω + η) := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ =>
  ⟨_, add_mem a a', add_mem b b', (c.and c').mono fun _ h => by simp [h]⟩
end

variable {l : Filter (J → ℂ_[p])} {σ τ : I → CylinderFunction ℂ_[p] J} (S : Sat s δ N) (h : ω ∈ forms (alg N))
include S h

theorem Sat.subst_mem (T : Thick l) (a : ∀ i, ⇑(σ i) ∈ germs l) (m : ∀ᶠ u in l, (σ · u) ∈ N) : subst σ ω ∈ forms (germs l) := by
  refine Algebra.adjoin_le (S := (forms _).comap (subst σ)) ?_ h
  rintro _ (⟨F, h, rfl⟩ | ⟨e, rfl⟩)
  · exact Algebra.subset_adjoin (.inl ⟨_, S.comp h (fun i _ => a i) m, (subst_fn σ F).symm⟩)
  change subst σ _ ∈ forms _
  induction e using ExteriorAlgebra.induction with
  | algebraMap c => simp
  | add _ _ a b => simpa using add_mem a b
  | mul _ _ a b => simpa using mul_mem a b
  | ι v =>
    rw [← v.sum_single, Finsupp.sum, map_sum, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨t, e⟩ := (dFn_ev (σ i)).exists
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, ← dX, subst_dX, e]
    exact Subalgebra.smul_mem _ (sum_mem fun j _ => gen_mem (T.pd (a i) j) _) _

variable (dg : ω ∈ deg k) (cl : ∀ u ∈ N, val u (d ω) = 0)
include dg cl

theorem Sat.cartan [DecidableEq I] {j : I} (disc : ∀ u ∈ N, ∀ t : ℂ_[p], ‖t‖ < 2 → u + t • Pi.single j 1 ∈ N) :
    ∃ η ∈ deg (k - 1), η ∈ forms (alg N) ∧ ∀ u ∈ N, val u (d η) = val (u + Pi.single j 1) ω - val u ω := by
  obtain ⟨T, hT⟩ := S.exists_int disc fun i => LinearMap.ext fun F => CylinderFunction.partialDeriv_comm₃ ..
  obtain ⟨x, ι, hx, ι1, hι⟩ : ∃ (x : I → Ext ℂ_[p] I) (ι : Ext ℂ_[p] I →ₗ[ℂ_[p]] Ext ℂ_[p] I), (∀ i, dX i = ofExt (x i)) ∧ ι 1 = 0 ∧
      ∀ i e, ι (x i * e) = (if i = j then e else 0) - x i * ι e :=
    ⟨_, CliffordAlgebra.contractLeft (Finsupp.lapply j), fun _ => rfl, CliffordAlgebra.contractLeft_one .., fun i e =>
      (CliffordAlgebra.contractLeft_ι_mul ..).trans (by simp [Finsupp.single_apply])⟩
  obtain ⟨H, hH⟩ : ∃ H : Form ℂ_[p] I →ₗ[ℂ_[p]] Form ℂ_[p] I, ∀ F e, H (fn F * ofExt e) = fn (T F) * ofExt (ι e) :=
    ⟨Form.tensor.symm.toLinearMap ∘ₗ TensorProduct.map T ι ∘ₗ Form.tensor.toLinearMap, by simp [gen_eq]⟩
  have cH (c ω) : coeff c (H ω) = T (coeff (c ∘ₗ ι) ω) := form_ind' ω (by simp [hH]) (by simp +contextual)
  have cd (ω) : ∀ᶠ t in atTop, ∀ c, coeff c (d ω) = ∑ i ∈ t, pd i (coeff (c ∘ₗ .mulLeft _ (x i)) ω) :=
    form_ind' ω (fun F e => (dFn_ev F).mono fun t h c => by
      simp only [d_gen, h, Finset.sum_mul, map_sum, hx, mul_assoc, ← map_mul, coeff_gen]; simp)
      fun _ _ a b => (Eventually.and a b).mono fun t h c => by simp only [map_add, h.1, h.2, Finset.sum_add_distrib]
  rw [mem_forms] at h
  refine ⟨H ω, (Submodule.span_le (p := (deg (k - 1)).comap H)).2 ?_ dg, mem_forms.2 fun c => by rw [cH]; exact (hT _ (h _)).1, fun u m => ?_⟩
  · clear dg
    rintro _ ⟨F, l, rfl, rfl⟩
    have e (l : List I) : (l.map dX).prod = ofExt (l.map x).prod := by simp [map_list_prod, funext hx, Function.comp_def]
    rw [SetLike.mem_coe, Submodule.mem_comap, e, hH, ← zero_add (_ - 1 : ℤ)]
    refine Form.deg_mul (fn_deg _) ?_
    induction l with
    | nil => simp [ι1]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, hι, map_sub]
      refine sub_mem ?_ (by simpa [hx] using Form.deg_mul (fn_mul_dX_mem_deg_one 1 i) ih)
      split_ifs
      exacts [Submodule.subset_span ⟨1, l, by simp [e]⟩, by simp]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun c => ?_)
  obtain ⟨t, a, b, mem⟩ := ((cd ω).and ((cd (H ω)).and (eventually_ge_atTop {j}))).exists
  simp only [map_sub, ← coeff_apply, sub_eq_zero, b, cH]
  have g := sum_mem (t := t) fun i _ => (hT _ (h ((c ∘ₗ .mulLeft _ (x i)) ∘ₗ ι))).2 i
  rw [← prod_mk_sum] at g
  refine S.intGraph_partialDeriv_eq_sub disc (h c) g (fun u m => ?_) m
  have e (i) : coeff ((c ∘ₗ .mulLeft _ (x i)) ∘ₗ ι) ω = (if i = j then coeff c ω else 0) - coeff ((c ∘ₗ ι) ∘ₗ .mulLeft _ (x i)) ω := by
    ext; split_ifs with e <;> simp [coeff_apply, hι, e]
  simp only [e, map_sub, Finset.sum_sub_distrib, ← a]
  simp [coeff_apply, cl u m, apply_ite (pd _), Finset.singleton_subset_iff.1 mem]

theorem Sat.homotopy (T : Thick l) (a : ∀ i, ⇑(σ i) ∈ germs l) (b : ∀ i, ⇑(τ i) ∈ germs l)
    (m : ∀ᶠ u in l, ∀ t : ℂ_[p], ‖t‖ < 2 → (fun i => σ i u + t * (τ i u - σ i u)) ∈ N) : IsExactGerm l k (subst τ ω - subst σ ω) := by
  classical
  let cyl (M : Set (J → ℂ_[p])) : Set (Option J → ℂ_[p]) := {u | u ∘ some ∈ M ∧ ‖u none‖ < 2}
  obtain ⟨l', B⟩ : ∃ l' : Filter _, l'.HasBasis (· ∈ l) cyl := ⟨_, (l.basis_sets.comap (· ∘ some)).inf_principal {u | ‖u none‖ < 2}⟩
  have sat {s δ M} (S : Sat s δ M) : Sat s.insertNone (min δ 2) (cyl M) := ⟨lt_min S.pos two_pos, fun u m v l =>
    ⟨S.mem _ m.1 _ fun i m => (l i (by simpa)).trans_le inf_le_left, by simpa using C.Rec.Ser.add_lt' ((l none (by simp)).trans_le inf_le_right) m.2⟩⟩
  have t : Tendsto (· ∘ some) l' l := fun M m => B.mem_of_superset m fun _ => And.left
  have T' : Thick l' := ⟨Option.forall.2 ⟨⟨2, B.mem_of_superset univ_mem fun _ h => h.2.le⟩, fun i => (T.bdd i).imp fun _ h => t.eventually h⟩, fun _ m =>
    let ⟨_, m, le⟩ := B.mem_iff.1 m; let ⟨_, m, le', _, _, S⟩ := T.sat _ m; ⟨_, B.mem_of_mem m, fun _ h => le ⟨le' h.1, h.2⟩, _, _, sat S⟩⟩
  let H (i) : CylinderFunction ℂ_[p] (Option J) := .rename some (σ i) + .X none * .rename some (τ i - σ i)
  have m : ∀ᶠ u in l', (H · u) ∈ N := B.mem_of_superset m fun u h => h.1 _ h.2
  have up {F} (h : F ∈ germs l) := T.comp h t fun i => T'.coord (some i)
  have an := S.subst_mem h T' (σ := H) (fun i => (germs _).add_mem (up (a i)) (mul_mem (T'.coord none) (up (sub_mem (b i) (a i))))) m
  obtain ⟨M, mM, good⟩ := B.smallSets.eventually_iff.1 ((forms_germs.1 an).and (eventually_smallSets_forall.2 m))
  obtain ⟨M, mM, le, _, _, S'⟩ := T.sat M mM
  obtain ⟨an, m⟩ := @good (cyl M) fun _ h => ⟨le h.1, h.2⟩
  obtain ⟨η, e1, e2, e3⟩ := (sat S').cartan an (subst_deg H dg) (fun u k => by simp only [d_subst, val_subst, cl _ (m u k), map_zero]) (j := none)
    fun u m t l => ⟨by simpa [Function.comp_def] using m.1, by simpa using C.Rec.Ser.add_lt' m.2 l⟩
  let E (c : CylinderFunction ℂ_[p] J) (i : Option J) := i.elim c .X
  have m : ∀ᶠ u in l, (E 0 · u) ∈ cyl M := eventually_of_mem mM fun u m => ⟨m, by simp [E]⟩
  refine ⟨_, subst_deg (E 0) e1, (sat S').subst_mem e2 T (Option.forall.2 ⟨zero_mem _, T.coord⟩) m, m.mono fun u m => ?_⟩
  have f0 : subst σ ω = subst (E 0) (subst H ω) := by rw [subst_subst]; exact congrArg (subst · ω) (by ext; simp [H, E, Function.comp_def])
  have f1 : subst τ ω = subst (E 1) (subst H ω) := by rw [subst_subst]; exact congrArg (subst · ω) (by ext; simp [H, E, Function.comp_def])
  have f2 : differentialSubstitution (E 1) = differentialSubstitution (E 0) := by
    have : dFn (1 : CylinderFunction ℂ_[p] J) = 0 := by rw [← d_fn, map_one, Form.d_one]
    ext (_ | i) <;> simp [differentialSubstitution, E, this]
  have f3 : (E 0 · u) + Pi.single none 1 = (E 1 · u) := by ext (_ | i) <;> simp [E]
  simp only [f0, f1, d_subst, map_sub, val_subst (E _), e3 _ m, f2, f3]

theorem Sat.near_id {l} {σ : I → CylinderFunction ℂ_[p] I} (T : Thick l) (m : N ∈ l) (a : ∀ i, ⇑(σ i) ∈ germs l) (near : ∀ i ∈ s, ∀ᶠ u in l, ‖σ i u - u i‖ < δ / 2) :
    IsExactGerm l k (ω - subst σ ω) := by
  suffices IsExactGerm l k (subst CylinderFunction.X ω - subst σ ω) by rwa [subst_X] at this
  refine S.homotopy (σ := σ) (τ := CylinderFunction.X) h dg cl T a T.coord ?_
  filter_upwards [m, s.eventually_all.2 near] with u m near t l
  refine S.mem u m _ fun i m => ?_
  rw [CylinderFunction.X_apply, show ∀ a, a + t * (u i - a) - u i = (a - u i) * (1 - t) from fun _ => by ring, norm_mul]
  exact (mul_lt_mul'' (near i m) (C.Rec.Ser.sub_lt' (by simp) l) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)

end AnalyticGerms₂
end ArtinSoluble.L.BerkovichSpaces
