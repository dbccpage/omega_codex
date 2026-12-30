import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Primitives.IteratedPrisms
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Primitives.Uniqueness
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
open ArtinSoluble.Z.K (Af Pl idem cob prism cob_cons cob_map map_cob cob_congr cob_apply cob_add cob_sub cob_smul cob_comm cob_cob cob_zero cob_mem)
open Kron hiding IsRes
open Matrix Filter Topology
open Ch.Shuffle (cob₂ cob_sign)
variable {p g : ℕ} {E k J : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k] [Fintype J] [DecidableEq J]
  {P : Set (Pl E)} {χ : Eˣ →* k} {y : J → Af E} {S T : Set (J → E)} {U : Set (J → Af E)}
open Meas FayIdentity

variable (k J P) in
def locals : Submodule k (Set (J → Af E) → Meas (J → half Pᶜ) k) where
  carrier := {M | IsDist (punct P) M ∧ ∀ U ψ, IsTest (punct P) U → Continuous ψ → (∀ y ∈ U, ψ (halves Pᶜ y) = 0) → M U ψ = 0}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun U ψ t c z => by simp [a.2 U ψ t c z, b.2 U ψ t c z]⟩
  smul_mem' r _ a := ⟨a.1.smul r, fun U ψ t c z => by simp [a.2 U ψ t c z]⟩

variable {M : Set (J → Af E) → Meas (J → half Pᶜ) k} {ψ : (J → half Pᶜ) → k}

theorem local_const (h : M ∈ locals k J P) (t : IsTest (punct P) U) (c : Continuous ψ) {a} (e : ∀ y ∈ U, ψ (halves Pᶜ y) = a) : M U ψ = a * mass (M U) := by
  rw [mass_apply, ← int_mul, ← sub_eq_zero, ← int_sub]; exact h.2 U _ t (c.sub continuous_const) (by simp +contextual [e])

theorem local_zero (h : M ∈ locals k J P) (t : IsTest (punct P) U) (z : ∀ V ⊆ U, IsTest (punct P) V → mass (M V) = 0) : M U = 0 := Meas.ext fun ψ c => by
  refine (h.1.map (.mk' (· ψ) fun _ _ => rfl)).eq_of_local .zero t fun y m => ?_
  filter_upwards [eventually_isTest (t.isOpen.mem_nhds m), eventually_isTest (((IsLocallyConstant.iff_continuous _).2 (c.comp continuous_halves)).eventually_eq y)] with V a b
  exact (local_const h (a.mono t.sub) c b.sub).trans (by rw [z V a.sub (a.mono t.sub), mul_zero])

theorem exists_local {m : Set (J → Af E) → k} (d : IsDist (punct P) m) : ∃ M ∈ locals k J P, ∀ U, IsTest (punct P) U → mass (M U) = m U := by
  obtain ⟨I, e⟩ := d.exists_linear (R := k)
  obtain ⟨I, rfl⟩ := I.exists_extend
  have z (U : Set (J → Af E)) (ψ : _ → k) (z : ∀ y ∈ U, ψ (halves Pᶜ y) = 0) : I (U.indicator (ψ ∘ halves Pᶜ)) = 0 :=
    (congrArg I (funext fun y => by simpa using z y)).trans I.map_zero
  have a {U} (t : IsTest (punct P) U) : IsMeas fun ψ => I (U.indicator (ψ ∘ halves Pᶜ)) := by
    refine ⟨fun c φ ψ _ _ => ?_, _, t.compact.image continuous_halves, fun ψ _ e => z U ψ (Set.forall_mem_image.1 e)⟩
    rw [← int_mul, ← int_add]; exact congrArg I (funext fun y => by by_cases m : y ∈ U <;> simp [m])
  refine ⟨fun U => .of fun ψ => I (U.indicator (ψ ∘ halves Pᶜ)), ⟨fun U V s t j => Meas.ext fun ψ c => ?_, fun U ψ t c e => (Meas.of_apply (a t) c).trans (z U ψ e)⟩,
    fun U t => (Meas.of_apply (a t) continuous_const).trans (e U t)⟩
  rw [Meas.add_apply, Meas.of_apply (a s) c, Meas.of_apply (a t) c, Meas.of_apply (a (s.union t)) c, Set.indicator_union_of_disjoint j, int_add]

theorem exists_dbl {c} (h : (lin J P χ).IsCocycle g c) (o : Fin g ≃ J) : ∃ b, IsDbl g P χ b ∧
    (∀ s U, IsTest (punct P) U → ∃ m, ps m = b [] s U ∧ mass m = prism (·, ⊥) (·, ⊤) (c · U) s) ∧ ∃ M ∈ locals k J P,
    (∀ U, cob₂ (b · · U) (.ofFn fun i => std E (o i)) [1] = ps (M U)) ∧ ∀ U, IsTest (punct P) U → U ⊆ gen k P (.range (std E)) → mass (M U) = cube o c U := by
  obtain ⟨H, H0, d, n, e⟩ := exists_prisms h o
  choose M l hM using fun t s => exists_local (d t s)
  have lc (t s) : (fun U => cob₂ (M · · U) t s) ∈ locals k J P := by
    convert sub_mem (cob_mem (s := t) fun t _ _ => l t s) (zsmul_mem (cob_mem (s := s) fun s _ _ => l t s) ((-1) ^ t.length)) using 2
    simp only [cob₂, Pi.sub_apply, Pi.smul_apply, cob_apply]
  have mc (t s) {U} (x : IsTest (punct P) U) : mass (cob₂ (M · · U) t s) = cob₂ (H · · U) t s := by simp only [cob₂, map_sub, map_zsmul, map_cob, hM _ _ U x]
  have pc (t s U) : cob₂ (fun t s => ps (M t s U)) t s = ps (cob₂ (M · · U) t s) := by simp only [cob₂, map_sub, map_zsmul, map_cob]
  refine ⟨fun t s U => ps (M t s U), ⟨fun t U x => ?_, fun t s => (l t s).1.map (AddMonoidHomClass.toAddMonoidHom ps), fun _ _ _ _ => Algebra.mem_sup_left (ps_mem _),
    fun γ t s U x => ?_, fun t s U _ _ x m n => ?_⟩, fun s U x => ⟨_, rfl, (hM _ _ U x).trans (H0 s U)⟩, _, lc _ _, pc _ _, fun U x m => (mc _ _ x).trans ((e U x).2.2 m)⟩
  · rw [local_zero (l t []) x fun V _ x => (hM _ _ V x).trans (n t V), map_zero]
  · have lg (t s) : (fun U => Meas.map (mat (half Pᶜ) γ⁻¹.val) (M t s (move P γ '' U))) ∈ locals k J P :=
      ⟨((l t s).1.image _ (punct_act γ)).map (AddMonoidHomClass.toAddMonoidHom (Meas.map _)), fun U ψ x c z => (Meas.map_apply c).trans ((l t s).2 _ _ (x.image _ (punct_act γ))
        (c.comp (map_continuous _)) (Set.forall_mem_image.2 fun y m => by simpa [move, halves_l, mat_mat, -coe_units_inv] using z y m))⟩
    rw [sub_eq_zero.1 (local_zero (sub_mem (l t s) (Submodule.smul_mem _ (χ γ.det) (lg (t.map γ.val.mulVec) (s.map (γ * ·))))) x fun V _ x => ?_),
      Pi.smul_apply, map_smul, map_smul, glPs_ps]
    · refine congrArg (χ γ.det • ps ·) (Meas.ext fun ψ c => ?_)
      rw [Meas.map_apply c, Meas.map_apply (c.comp' (map_continuous _))]; simp only [mat_mat, Units.mul_inv, mat_one]; rfl
    rw [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, mass_gl, hM _ _ V x, hM _ _ _ (x.image _ (punct_act γ))]
    exact sub_eq_zero.2 ((e V x).1 γ t s).symm
  · rw [pc, local_zero (lc t s) x fun V u x => (mc t s x).trans ((e V x).2.1 t s (u.trans m) n), map_zero]

variable (J P) in
def both : (J → Af E) ≃ₜ (J → half P) × (J → half Pᶜ) :=
  ⟨(Equiv.piCongrRight fun _ => (sp P).toEquiv).trans (.arrowProdEquivProdArrow ..), continuous_halves.prodMk continuous_halves,
    continuous_pi fun i => (sp P).symm.continuous.comp ((continuous_apply i).fst'.prodMk (continuous_apply i).snd')⟩

theorem all_halves {Q : (J → half P) × (J → half Pᶜ) → Prop} (h : ∀ y, Q (halves P y, halves Pᶜ y)) : ∀ z, Q z := (both J P).surjective.forall.2 h
theorem ind_halves : (ind U (halves P y, halves Pᶜ y) : k) = U.indicator 1 y := congrArg (U.indicator 1) ((both J P).symm_apply_apply y)
theorem isSchwartz_ind_of_isTest (t : IsTest (punct P) U) : IsSch (ind (P := P) (k := k) U) := schwartz_comp_closedEmbedding (schwartz_indicator t.univ) (both J P).symm.isClosedEmbedding

theorem ind_zero (t : IsTest (punct P) U) (l) : ind (P := P) (k := k) U (0, l) = 0 :=
  all_halves (Q := fun z => z.1 = 0 → ind U z = (0 : k)) (fun y (e : halves P y = 0) => ind_halves.trans (Set.indicator_of_notMem
    (fun m => (t.sub m).1 (funext fun i => congrArg Subtype.val (congrFun e i))) _)) (0, l) rfl

theorem ind_dist {Z : Type} [AddCommGroup Z] {f : ((J → half P) × (J → half Pᶜ) → k) → Z} (h : ∀ φ ψ, IsSch φ → IsSch ψ → f (φ + ψ) = f φ + f ψ) :
    IsDist (punct P) fun U => f (ind U) := fun _ _ s t d =>
  .trans (congrArg f (funext fun _ => congrFun (Set.indicator_union_of_disjoint d _) _)) (h _ _ (isSchwartz_ind_of_isTest s) (isSchwartz_ind_of_isTest t))

variable {D : Kernel p E (half P) (half Pᶜ) k}

theorem isDbl {o : Fin g ≃ J} {a} (h : IsPrim χ D o a) : IsDbl g P χ fun t s U => a t s (ind U) := by
  refine ⟨fun t U x => h.nil t _ (isSchwartz_ind_of_isTest x), fun t s => ind_dist (h.add t s), fun t s U x => h.mem t s _ (isSchwartz_ind_of_isTest x), fun γ t s U x => ?_, fun t s U n l x m e => ?_⟩
  · refine .trans (congrArg (χ γ.det • a _ _ ·) (funext (all_halves ((move P γ).surjective.forall.2 fun y => ?_)))) (h.eqv γ t s _ (isSchwartz_ind_of_isTest x))
    rw [ind_halves]
    refine (Set.indicator_image (move P γ).injective).trans ?_
    simp [move, halves_l, halves_x, mat_mat, ← transpose_mul, -coe_units_inv, ind_halves]
  obtain rfl | ⟨y, u⟩ := U.eq_empty_or_nonempty
  · simp [cob₂, (ind_dist (h.add _ _)).empty]
  refine h.low t s _ (isSchwartz_ind_of_isTest x) (ind_zero x) (fun z => (m u).1 0 z (zero_mem _)) n l (all_halves fun y n => ?_)
  obtain ⟨ξ, b, z⟩ := (m (Set.mem_of_indicator_ne_zero (ind_halves.symm.trans_ne n))).2 _ le_rfl e
  obtain ⟨η, c, n⟩ := notMem_blind_iff_exists_addChar.1 b
  exact ⟨η.compAddMonoidHom (form (half Pᶜ) ξ), c.comp (form _ ξ).continuous, fun v m b => by simp [z v m], n⟩

theorem prod_const {B : J → Set (half Pᶜ)} {m : J → Meas (half Pᶜ) k} (o : ∀ i, IsSupportedOnSet (B i) (m i)) {a : k} (s : Finset J) (c : Continuous ψ)
    (e : ∀ l : J → half Pᶜ, (∀ i, if i ∈ s then l i ∈ B i else l i = 0) → ψ l = a) :
    (∏ i ∈ s, Meas.map (line (half Pᶜ) (std E i)) (m i)) ψ = a * ∏ i ∈ s, mass (m i) := by
  induction s using Finset.induction generalizing ψ with
  | empty => simpa [c] using e 0
  | insert i s n ih =>
    rw [Finset.prod_insert n, Finset.prod_insert n, Meas.mul_apply c, Meas.map_apply (by cts), mul_left_comm, mass_apply, ← int_mul']
    refine (o i).congr (fun b k => ?_) (by cts)
    rw [one_mul]
    refine ih (by cts) fun l h => e _ fun j => ?_
    have := h j
    by_cases q : j = i
    · subst q; rw [if_neg n] at this; simpa [this]
    · simpa [q] using this

theorem exists_box {x : J → half P} {N} (h : N ∈ 𝓝 x) {n : J → Set (half P)} (a : ∀ i, n i ∈ 𝓝 (x i)) :
    ∃ A : J → Set (half P), (∀ i, IsTest (n i) (A i)) ∧ (∀ i, x i ∈ A i) ∧ ∀ z, (∀ i, z i ∈ A i) → z ∈ N := by
  rw [nhds_pi, Filter.mem_pi] at h
  obtain ⟨I, -, v, b, l⟩ := h
  choose A t m using fun i => exists_test (inter_mem (a i) (b i))
  exact ⟨A, fun i => (t i).mono Set.inter_subset_left, m, fun z m => l fun i _ => ((t i).sub (m i)).2⟩

variable [Fact p.Prime] [CharP k p] {F : ((J → half P) × (J → half Pᶜ) → k) → PseudoMeasureFunctions (half P) (half Pᶜ) k J}

variable (k) in
def Small (A : Set (half P)) (B : Set (half Pᶜ)) : Prop := IsTest {0}ᶜ A ∧ ∃ (η : AddChar (half Pᶜ) k) (a : k), Continuous η ∧ a ≠ 1 ∧ IsTest {l | η l = a} B

theorem Small.test {A : Set (half P)} {B} : Small k A B → IsTest (punct P) (sp P ⁻¹' A ×ˢ B) := fun ⟨a, η, _, _, n, b⟩ =>
  (test_pre (sp P).isHomeomorph (a.prod b).univ).of_sub fun y m => ⟨fun e => a.sub m.1 (Subtype.ext e),
    fun e => n ((b.sub m.2).symm.trans ((congrArg η (show (sp P y).2 = 0 from Subtype.ext e)).trans η.map_zero_eq_one))⟩

theorem top_box (h : IsTop D F) : ∃ c : k, c ≠ 0 ∧ ∀ (A : J → Set (half P)) (B : J → _), (∀ i, Small k (A i) (B i)) →
    F (ind (Set.univ.pi fun i => sp P ⁻¹' A i ×ˢ B i)) 0 =
      ps (c • ∏ i, Meas.map (line (half Pᶜ) (std E i)) (D.katz fun y => (A i).indicator 1 y.1 * (B i).indicator 1 y.2)) := by
  classical
  obtain ⟨ρ, r, r0, po⟩ := h.polar
  refine (D.top_value r).imp fun c => .imp_right fun v A B s => ?_
  choose tA η a cη a1 tB using s
  have pi {Z : Type} (A : J → Set Z) (x : J → Z) : ∏ i, (A i).indicator (1 : Z → k) (x i) = (Set.univ.pi A).indicator 1 x := by
    simp [Set.indicator_apply, Finset.prod_boole]
  obtain ⟨φ, hφ⟩ : ∃ φ : (J → half P) × (J → half Pᶜ) → k, φ = fun y => (Set.univ.pi A).indicator 1 y.1 * (Set.univ.pi B).indicator 1 y.2 := ⟨_, rfl⟩
  have sB := schwartz_indicator (k := k) (IsTest.pi tB).univ
  have s : IsSch φ := hφ ▸ (schwartz_indicator (IsTest.pi tA).univ).prod sB
  have val {y} (n : φ y ≠ 0) (i) : η i (y.2 i) = a i := by
    rw [hφ] at n; exact (tB i).sub (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul n) i trivial)
  refine .trans (congrArg (F · 0) (funext (all_halves fun y => ?_))) (v (fun i => (A i).indicator 1) (fun i => (B i).indicator 1)
    (.mk' (fun t => F (t • φ)) fun _ _ => by rw [add_smul, h.add _ _ (s.smul _) (s.smul _)])
    (fun i => ⟨schwartz_indicator (tA i).univ, schwartz_indicator (tB i).univ, Set.indicator_of_notMem (fun m => (tA i).sub m rfl) _⟩) (fun t => ⟨h.mem _ (s.smul t), ?_⟩)
    fun i => ⟨η i, cη i, a i, a1 i, fun l n => (tB i).sub (Set.mem_of_indicator_ne_zero n), fun t => (h.twist _ _ _ (s.smul t) fun j y n => ?_).trans (congrArg F (funext fun y => ?_))⟩)
  · simp only [ind_halves, one_smul, hφ, ← pi, ← Finset.prod_mul_distrib, ← Set.indicator_prod_one]; rfl
  · have lo {q} (m : q ∈ lower (Lam (half Pᶜ) k) (std E)) : ((Set.univ.pi A).indicator (1 : (J → half P) → k) · • q) ∈ lower (D.arr J).ArrangementSubalgebra (std E) := by
      induction m using Submodule.iSup_induction' with
      | mem i q m => exact Submodule.mem_iSup_of_mem i (D.smul_mem_arrangementFunctions (schwartz_indicator (IsTest.pi tA).univ) m)
      | zero => simp only [smul_zero]; exact zero_mem _
      | add _ _ _ _ a b => simp only [smul_add]; exact add_mem a b
    refine (congrArg (· ∈ _) (funext fun x => ?_)).mp (add_mem (po _ (s.smul t)) (lo (r.lin t _ 0 sB .zero)))
    simp only [pi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, AddMonoidHom.mk'_apply, r0, add_zero, congrFun hφ]
    by_cases m : x ∈ Set.univ.pi A
    · simp only [Set.indicator_of_mem m, Pi.one_apply, one_mul, one_smul]; exact sub_add_sub_cancel ..
    · simp [Set.indicator_of_notMem m, ← Pi.zero_def, r0]
  · exact ⟨(η j).compAddMonoidHom (Pi.evalAddMonoidHom (fun _ => half Pᶜ) j), (cη j).comp (continuous_apply j),
      Set.forall_mem_image.2 fun i (q : i ≠ j) b => by simp [q], (val (right_ne_zero_of_mul n) j).trans_ne (a1 j)⟩
  · by_cases n : φ y = 0 <;> simp [n, val, mul_assoc]

theorem top_eq [Nonempty J] (h : IsTop D F) (l : M ∈ locals k J P) {u : k} (u0 : u ≠ 0)
    (e : ∀ (A : J → Set (half P)) (B : J → _), (∀ i, Small k (A i) (B i)) → (Set.univ.pi fun i => sp P ⁻¹' A i ×ˢ B i) ⊆ gen k P (.range (std E)) →
      ∏ i, D.μ (fun y => (A i).indicator 1 y.1 * (B i).indicator 1 y.2) = u * mass (M (Set.univ.pi fun i => sp P ⁻¹' A i ×ˢ B i))) :
    ∃ c : k, c ≠ 0 ∧ ∀ U, IsTest (punct P) U → U ⊆ gen k P (.range (std E)) → F (ind U) 0 = c • ps (M U) := by
  obtain ⟨c, c0, v⟩ := top_box h
  refine ⟨c * u, mul_ne_zero c0 u0, fun U t m => ?_⟩
  suffices key : ∀ ψ, Continuous ψ → ∃ m : Meas (J → half Pᶜ) k, m ψ = 0 ∧ ps m = F (ind U) 0 - (c * u) • ps (M U) by
    obtain ⟨m, -, e⟩ := key 0 continuous_const
    rw [← sub_eq_zero, ← e, show m = 0 from Meas.ext fun ψ c => let ⟨_, a, b⟩ := key ψ c; ps_injective (b.trans e.symm) ▸ a, map_zero]
  intro ψ cψ
  refine ((ind_dist (f := (F · 0)) fun _ _ a b => congrFun (h.add _ _ a b) 0).sub ((l.1.map (AddMonoidHomClass.toAddMonoidHom ps)).smul (c * u))).mem_of_cover t
    (Q := (AddMonoidHom.mk' (fun m : Meas _ k => m ψ) fun _ _ => Meas.add_apply).ker.map (AddMonoidHomClass.toAddMonoidHom ps))
    (𝓑 := {V | V ⊆ U ∧ ∃ (A : J → Set (half P)) (B : J → _) (a : k), V = (Set.univ.pi fun i => sp P ⁻¹' A i ×ˢ B i) ∧ (∀ i, Small k (A i) (B i)) ∧
      ∀ l, (∀ i, l i ∈ B i) → ψ l = a}) ?_ ?_ fun y hy => ?_
  · rintro _ ⟨le, A, B, a, rfl, s, z⟩ _ ⟨-, A', B', -, rfl, s', -⟩
    refine ⟨Set.inter_subset_left.trans le, fun i => A i ∩ A' i, fun i => B i ∩ B' i, a,
      by simp only [← Set.prod_inter_prod, Set.preimage_inter, Set.pi_inter_distrib], fun i => ?_, fun l m => z l fun i => (m i).1⟩
    obtain ⟨⟨x, η, a, c, n, y⟩, x', _, _, -, -, y'⟩ := And.intro (s i) (s' i)
    exact ⟨x.inter x'.isClopen, η, a, c, n, y.inter y'.isClopen⟩
  · rintro _ ⟨le, A, B, a, rfl, s, z⟩
    have x := (IsTest.pi fun i => (s i).test).mono (Lin.pi_punct P)
    have sc (i) : IsSch fun y : half P × half Pᶜ => ((A i).indicator 1 y.1 * (B i).indicator 1 y.2 : k) :=
      let ⟨a, _, _, _, _, b⟩ := s i; (schwartz_indicator a.univ).prod (schwartz_indicator b.univ)
    refine ⟨x, ?_⟩
    rw [v A B s, AddMonoidHom.coe_coe, ← map_smul, ← map_sub]
    refine AddSubgroup.mem_map_of_mem (AddMonoidHomClass.toAddMonoidHom (ps (U := J → half Pᶜ) (k := k))) (AddMonoidHom.mem_ker.2 ?_)
    try rw [Algebra.algebraMap_self_apply]
    rw [AddMonoidHom.mk'_apply, Meas.sub_apply, Meas.smul_apply, Meas.smul_apply, local_const l x cψ fun y m => z _ fun i => (m i trivial).2,
      prod_const (B := B) (a := a) (fun i f c z => ?_) _ cψ (by simpa using z)]
    · rw [Finset.prod_congr rfl fun i _ => mass_apply.trans (D.katz_apply (sc i) continuous_const)]
      simp only [mul_one, e A B s (le.trans m)]; ring
    exact (D.katz_apply (sc i) c).trans ((congrArg D.μ (funext fun y => by by_cases m : y.2 ∈ B i <;> simp [m, z])).trans D.μ.map_zero)
  have nb (i : J) : std E i ∉ blindCharacterTrivialForms k P y := fun b => by
    obtain ⟨ξ, n, z⟩ := (m hy).2 (std E '' {i}ᶜ) (Set.image_subset_range ..) (ne_top_of_le_ne_top (Lin.kr_ne_top_of_ne_zero (std_ne E i))
      (Submodule.span_le.2 (Set.forall_mem_image.2 fun j (q : j ≠ i) => by simp [q])))
    refine n ((congrArg (· ∈ _) (funext fun j => ?_)).mp (Submodule.smul_mem _ (ξ i) b))
    by_cases q : j = i; simp [q]
    simpa [q] using (z _ ⟨j, q, rfl⟩).symm
  simp only [notMem_blind_iff_exists_addChar, form_single] at nb
  choose η cη n using nb
  obtain ⟨N, a, N', b, le⟩ := mem_nhds_prod_iff (x := halves P y) (y := halves Pᶜ y).1 ((both J P).isOpenMap.image_mem_nhds (t.isOpen.mem_nhds hy))
  obtain ⟨A, tA, mA, lA⟩ := exists_box a (n := fun _ => {0}ᶜ) fun i => compl_singleton_mem_nhds (by simpa only [killed_iff, form_single] using (m hy).1 _ ⟨i, rfl⟩)
  obtain ⟨B, tB, mB, lB⟩ := exists_box (inter_mem b (((IsLocallyConstant.iff_continuous _).2 cψ).eventually_eq _))
    fun i => ((IsLocallyConstant.iff_continuous _).2 (cη i)).eventually_eq (halves Pᶜ y i)
  have le : (Set.univ.pi fun i => sp P ⁻¹' A i ×ˢ B i) ⊆ U := fun z m =>
    (both J P).injective.mem_set_image.1 (le ⟨lA _ fun i => (m i trivial).1, (lB _ fun i => (m i trivial).2).1⟩)
  exact ⟨_, ⟨le, A, B, _, rfl, fun i => ⟨tA i, η i, _, cη i, n i, tB i⟩, fun l m => (lB l m).2⟩, fun i _ => ⟨mA i, mB i⟩, le⟩

end ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
