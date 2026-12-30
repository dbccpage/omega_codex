import Gln.GaussianModel.Arakelov.Currents.CycleModels.ToricProducts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus Submodule
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
variable {σ ι A σ' ι' A' σ'' ι'' A'' X X' F R E : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype σ'] [Fintype ι'] [DecidableEq ι']
  [Nonempty ι'] [CommRing A'] [Algebra ℂ A'] [Fintype σ''] [Fintype ι''] [DecidableEq ι''] [Nonempty ι''] [CommRing A''] [Algebra ℂ A''] [OpField F] [OpField R] [Algebra Qbar F]
  [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {Y' : Locus σ' ι' A'} {Y'' : Locus σ'' ι'' A''} {τ : Maass.Scale} [Divisible τ]
  {J : τ → Ideal A} {a b : ι → ℚ} {D : MetrisedLineBundle σ ι}

variable (X Y τ) in
structure Grid where
  {Λ : Type}
  [fintype : Fintype Λ]
  [dec : DecidableEq Λ]
  legs : Λ ↪ Site
  pt : X → ∀ i : τ, (Λ → Fin (τ.N i)) → Y.sphere

namespace Grid
attribute [instance] fintype dec
variable (Q : Grid X Y τ)

abbrev Idx (i : τ) := Q.Λ → Fin (τ.N i)

@[simps] def sample : Sample X Y τ := ⟨fun x i c => Q.pt x i (c ∘ Q.legs), univ.map Q.legs, fun _ _ _ _ e => congrArg _ (funext fun _ => e _ (by simp))⟩

abbrev comap (π : X' → X) : Grid X' Y τ := ⟨Q.legs, Q.pt ∘ π⟩

def Nodes {κ : Type} (a : ι → ℚ) (x : κ → X) : Prop := ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ f ∈ Y.deg (τ.N i • a), ∀ c,
  (∀ k j, ‖Y.ev (Q.pt (x k) i j) f‖ ≤ c) → ∀ v, ‖Y.ev v f‖ ≤ Real.exp (ε * τ.N i) * c

def Sees : Prop := ∀ a, ∃ (κ : Type) (_ : Fintype κ) (x : κ → X), Q.Nodes a x

variable (J a) in
def Holds (f : ∀ i, Q.Idx i → A) : Prop := ∃ c : ℕ, ∀ᶠ i in τ.𝒰, ∀ k, f i k ∈ J i ∧ f i k ∈ Y.deg (τ.N i • a) ∧ ∀ v, ‖Y.ev v (f i k)‖ ≤ Real.exp (c * τ.N i)

def table (f : ∀ i, Q.Idx i → A) (x : X) (i : τ) : Matrix (Q.Idx i) (Q.Idx i) ℂ := .of fun j k => Y.ev (Q.pt x i j) (f i k)

variable {Q}

theorem Holds.mem {f} (h : Q.Holds J a f) (x) : .ofMatrix Q.legs (Q.table f x) ∈ Legs.sized Moderate Q.sample.legs :=
  Legs.ofMatrix_mem _ fun _ e => h.imp fun _ h => (h.and e).mono fun _ ⟨h, _, k, e⟩ => e ▸ (h k).2.2 _

theorem Sees.comap (h : Q.Sees) {π : X' → X} (s : Surjective π) : (Q.comap π).Sees := fun a =>
  let ⟨κ, f, x, h⟩ := h a; ⟨κ, f, surjInv s ∘ x, by simpa only [Nodes, comp_apply, surjInv_eq] using h⟩

theorem Nodes.exists_forms {κ : Type} [Fintype κ] {x : κ → X} (h : Q.Nodes a x) (J : τ → Ideal A) : ∃ g : κ → ∀ i, Q.Idx i → A,
    ∀ ε > 0, ∀ᶠ i in τ.𝒰, (∀ k j, g k i j ∈ J i ∧ g k i j ∈ Y.deg (τ.N i • a) ∧ ∀ v, ‖Y.ev v (g k i j)‖ ≤ Real.exp (ε * τ.N i)) ∧
      ∀ f ∈ J i, f ∈ Y.deg (τ.N i • a) → ∑ k, ∑ j, Y.ev (Q.pt (x k) i j) f • g k i j = f := by
  classical
  let K i := (J i).restrictScalars ℂ ⊓ Y.deg (τ.N i • a)
  obtain ⟨g, e⟩ := (skolem (P := fun i (g : κ × Q.Idx i → K i) => (∀ p k j, ‖Y.ev (Q.pt (x k) i j) (g p)‖ ≤ 1) ∧ ∀ f ∈ K i, ∑ p, Y.ev (Q.pt (x p.1) i p.2) f • (g p : A) = f)).1 <|
    (h 1 one_pos).mono fun i h => by
      obtain ⟨y, g, le, sum⟩ := Y.exists_fekete (Set.finite_range fun p : κ × _ => Q.pt (x p.1) i p.2).isCompact (K i) fun f m z =>
        eq_zero_of_ev m.2 (by simpa using h f m.2 0 fun k j => by simp [z _ ⟨(k, j), rfl⟩])
      choose p e using fun n => (y n).2
      have inj : Injective p := fun m n eq => by
        have : Surjective (LinearMap.pi fun n => (Y.ev (y n)).toLinearMap ∘ₗ (K i).subtype) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 fun f g eq =>
          Subtype.ext ((sum f f.2).symm.trans (.trans (sum_congr rfl fun n _ => congr($eq n • _)) (sum g g.2)))
        obtain ⟨f, h⟩ := this (·.1)
        exact Fin.ext (Nat.cast_injective ((congrFun h m).symm.trans (.trans (by simp [← e, eq]) (congrFun h n))))
      refine ⟨extend p g 0, fun q k j => ?_, fun f m => .trans (Fintype.sum_of_injective p inj _ _ (fun q n => by simp [extend_apply' _ _ _ n]) (by simp [inj.extend_apply, ← e])).symm (sum f m)⟩
      obtain ⟨n, rfl⟩ | n := em (∃ n, p n = q)
      exacts [inj.extend_apply g 0 n ▸ le _ _ ⟨(k, j), rfl⟩, by simp [extend_apply' _ _ _ n]]
  exact ⟨fun k i j => g i (k, j), fun ε l => ((h ε l).and e).mono fun i ⟨h, e⟩ =>
    ⟨fun k j => ⟨(g ..).2.1, (g ..).2.2, by simpa using h _ (g i (k, j)).2.2 1 (e.1 _)⟩, fun f p q => (Fintype.sum_prod_type' _).symm.trans (e.2 f ⟨p, q⟩)⟩⟩

end Grid

theorem exists_swap (𝔓 : Infinite τ γ E) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (l l' : Λ ↪ Site) : ∃ u ∈ Legs.sized (Moderate (τ := τ)), 0 ≤ v (𝔓.legs.op u) ∧ (∃ w ∈ Legs.sized Moderate, u * w = 1) ∧
    ∀ m, u * .ofMatrix l m = .ofMatrix l' m * u := by
  classical
  obtain ⟨T, _, e, a, b, rfl, rfl⟩ : ∃ (T : Type) (_ : Fintype T) (e : T ↪ Site) (a b : Λ ↪ T), a.trans e = l ∧ b.trans e = l' :=
    ⟨↥(Set.range l ∪ .range l'), inferInstance, .subtype _, l.codRestrict _ (by simp), l'.codRestrict _ (by simp), rfl, rfl⟩
  obtain ⟨g, eq⟩ := Equiv.Perm.exists_extending_pair a b a.injective b.injective
  let P (g : Equiv.Perm T) (i : τ) : Rows (T → Fin (τ.N i)) ℂ := ⟨fun x => .single (x ∘ g) 1⟩
  have mem g : (Legs.mk fun i => Rows.shift e (P g i)) ∈ Legs.sized Moderate := by
    simpa [Legs.ofMatrix_apply] using Legs.ofMatrix_mem (S := .univ) e (f := fun i => Rows.ofMatrix.symm (P g i))
      (.const (RingClosed.one (P := Moderate)) fun _ _ _ => Finsupp.single_apply_mem _)
  have int := 𝔓.le_v (c := 0) e (f := fun i => Rows.ofMatrix.symm (P g i)) fun _ h ε l => h.mono fun _ ⟨_, _, e⟩ =>
    le_trans (by rw [← e]; change ‖Finsupp.single _ (1 : ℂ) _‖ ≤ _; rw [Finsupp.single_apply]; split_ifs <;> simp) (Real.one_le_exp (by simp; positivity))
  refine ⟨_, mem g, by simpa [Legs.ofMatrix_apply] using int, ⟨_, mem g.symm, Legs.mk_congr fun i => (map_mul ..).symm.trans (.trans (congrArg _ (by ext1; simp [P, Rows.mul_row, comp_assoc])) (map_one _))⟩,
    fun m => Legs.mk_congr fun i => ?_⟩
  change Rows.shift e _ * Rows.shift _ _ = Rows.shift _ _ * Rows.shift e _
  simp only [← Rows.shift_shift, ← map_mul]; congr 1; ext1 x
  have k j : extend b j x ∘ g = extend a j (x ∘ g) := funext fun s => by
    obtain ⟨_, rfl⟩ | n := em (∃ j, a j = s)
    · simp [eq, a.injective.extend_apply, b.injective.extend_apply]
    · rw [comp_apply, extend_apply' _ _ _ n, extend_apply' _ _ _ (by simpa [← eq] using n)]; rfl
  simp [P, Rows.mul_row, Rows.shift, Rows.Lens.hom_row, Rows.lens, comp_assoc, show g ∘ a = b from funext eq]
  simp [Finsupp.linearCombination_apply, Finsupp.mapDomain, k]

theorem ofMatrix_mul {Λ Λ' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ'] (l : Λ ⊕ Λ' ↪ Site) (f g) :
    (.ofMatrix (.trans .inl l) f * .ofMatrix (.trans .inr l) g : Legs τ ℂ) = .ofMatrix l fun i => .of fun p q => f i (p ∘ .inl) (q ∘ .inl) * g i (p ∘ .inr) (q ∘ .inr) :=
  Legs.mk_congr fun i => by
    change Rows.shift _ (Rows.ofMatrix (f i)) * Rows.shift _ (Rows.ofMatrix (g i)) = Rows.shift _ (Rows.ofMatrix (.of _))
    simp only [← Rows.shift_shift, ← map_mul]; congr 1; ext x y
    have e p q : extend Sum.inr q (extend Sum.inl p x) = y ↔ q = y ∘ .inr ∧ p = y ∘ .inl := by
      simp [funext_iff, Sum.inl_injective.extend_apply, Sum.inr_injective.extend_apply, and_comm]
    classical
    rw [Rows.shift_mul_shift (by simp)]
    simp [Finsupp.sum_fintype, Finsupp.single_apply, Embedding.inl, Embedding.inr, e, ite_and, -Finsupp.single_mul]; rfl

namespace Infinite
variable (𝔓 : Infinite τ γ E) (Q : Grid X Y τ) {w : X → E}

def vector (f : ∀ i, Q.Idx i → A) (x : X) : E := 𝔓.legs.op (.ofMatrix Q.legs (Q.table f x))

def mark (J : τ → Ideal A) (a : ι → ℚ) : Lat X E := span _ {(𝔓.vector Q f · * c) | (f) (_ : Q.Holds J a f) (c)}

variable (X E) in
def whole : Lat X E := ⟨⟨⟨{w | ∀ x, 0 ≤ v (w x)}, fun h k x => le_v_add (h x) (k x)⟩, by simp⟩, fun c _ h x => (integers E).mul_mem (h x) c.unop.2⟩

def integral (P : Sample X Y τ) (D : MetrisedLineBundle σ ι) : Lat X E := ⨅ (a) (f ∈ (Y.singles τ).deg ((a, 0) - D)), (whole X E).comap (.mulLeft _ (𝔓.act P f))

variable {𝔓 Q} {P : Sample X Y τ}

theorem mark_le {L} : 𝔓.mark Q J a ≤ L ↔ ∀ f, Q.Holds J a f → ∀ c, (𝔓.vector Q f · * c) ∈ L := span_le.trans ⟨fun h f m c => h ⟨f, m, c, rfl⟩, fun h _ ⟨f, m, c, e⟩ => e ▸ h f m c⟩

theorem vector_mem {f} (h : Q.Holds J a f) (c) : (𝔓.vector Q f · * c) ∈ 𝔓.mark Q J a := mark_le.1 le_rfl f h c

theorem mem_mark {f} (h : Q.Holds J a f) (c) (e : ∀ x, w x = 𝔓.vector Q f x * c) : w ∈ 𝔓.mark Q J a := funext e ▸ vector_mem h c

theorem mark_mono {I} (l : J ≤ I) : 𝔓.mark Q J a ≤ 𝔓.mark Q I a := mark_le.2 fun _ h => vector_mem (h.imp fun _ h => h.mono fun i h k => (h k).imp_left (@l i _))

theorem mul_mem_mark (h : w ∈ 𝔓.mark Q J a) (c) : (w · * c) ∈ 𝔓.mark Q J a := by
  induction h using span_induction generalizing c with
  | mem _ h => obtain ⟨f, h, d, rfl⟩ := h; simpa only [mul_assoc] using vector_mem h _
  | zero => simp [← Pi.zero_def]
  | add _ _ _ _ p q => simpa [add_mul] using! add_mem (p c) (q c)
  | smul d _ _ p => simpa [mul_assoc] using p _

theorem coef_mem_mark (x) : 𝔓.mark Q J a ≤ (𝔓.mark Q J a).comap (Module.toModuleEnd _ _ (𝔓.coef x)) :=
  mark_le.2 fun _ h c => mem_mark h (𝔓.coef x * c) fun _ => (𝔓.commute _ x.unop).symm.left_comm c

theorem act_mul {f g} (a : f ∈ Y.tame τ) (b : g ∈ Y.tame τ) : 𝔓.act P (f * g) = 𝔓.act P f * 𝔓.act P g := (𝔓.acts P).map_mul ⟨f, a⟩ ⟨g, b⟩

theorem act_mark {f : τ → A} {I} (m : ↑f ∈ (Y.singles τ).deg D) (mul : ∀ᶠ i in τ.𝒰, ∀ g ∈ J i, f i * g ∈ (I i : Ideal A)) (a) :
    𝔓.mark Q J a ≤ (𝔓.mark Q I (a + D.1)).comap (.mulLeft _ (𝔓.act Q.sample f)) := mark_le.2 fun u h c => by
  obtain ⟨t, g, s, eq⟩ := m
  obtain ⟨_, d, l, e⟩ := id t
  replace l : ∀ᶠ i in τ.𝒰, ∀ v, ‖Y.ev v (f i)‖ ≤ Real.exp (d * τ.N i) := (l.and (Germ.coe_eq.1 e)).mono fun _ h => h.2 ▸ h.1
  refine mem_mark (f := fun i k => f i * u i k) (h.imp' (d + ·) fun _ h => ?_) c fun x => (mul_assoc ..).symm.trans (congrArg (· * c) ?_)
  swap
  · refine (𝔓.op_mul (Q.sample.hom_mem x t) (h.mem x)).symm.trans (congrArg _ ?_)
    rw [show Q.sample.hom x f = _ from diag_eq Q.legs _]; simp only [Grid.sample_pt, extend_comp Q.legs.injective, vary_const, ← map_mul]; congr; ext; simp [Grid.table]
  filter_upwards [h, l, Small.congr s (Germ.coe_eq.1 eq) 1 one_pos, mul] with i h l s mul k
  exact ⟨mul _ (h k).1, by simpa [add_comm] using Locus.mul_mem s.mem (h k).2.1, fun v => by simpa [add_mul, Real.exp_add] using norm_mul_le_of_le (l v) ((h k).2.2 v)⟩

theorem stable_mark : (𝔓.space Q.sample).Stable (Y.singles τ) (𝔓.mark Q J ·.1) := ⟨And.left, fun {_ f} => f.inductionOn fun _ m _ =>
  act_mark m (.of_forall fun _ _ => Ideal.mul_mem_left _ _) _⟩

theorem mem_integral : w ∈ 𝔓.integral P D ↔ ∀ a, ∀ f ∈ (Y.singles τ).deg ((a, 0) - D), 𝔓.act P f * w ∈ whole X E := by simp [integral]

theorem stable_integral : (𝔓.space P).Stable (Y.singles τ) (𝔓.integral P) := ⟨And.left, fun m _ _ h => mem_integral.2 fun a _ i => by
  simpa [act_mul i.1 m.1, mul_assoc] using mem_integral.1 h a _ (Graded.mul_mem i m)⟩

@[simp] theorem integral_degree : 𝔓.integral P (a, 0) = whole X E := le_antisymm
  (fun w h => Set.mem_of_eq_of_mem ((𝔓.space P).form_one (one_mem _) w).symm (mem_integral.1 h a 1 (Graded.cast (Graded.one_mem _) (sub_self _).symm))) fun w h =>
    mem_integral.2 fun _ _ ⟨_, f, s, e⟩ x => e ▸ (integers E).mul_mem (𝔓.le_v_diag (c := 0) (fun i _ _ e => congrArg (Y.ev · (f i)) (P.depends x i e))
      fun ε l => (s ε l).mono fun _ s _ => (s.le _).trans (by simp [mul_comm])) (h x)

theorem countable (T : Finset Site) : (𝔓.owner ⁻¹' T).Countable := by simpa using T.countable_toSet.biUnion fun s _ => (𝔓.fibre s).1

theorem IsFamily.mem {U : Region X'} {t f} (h : 𝔓.IsFamily U t f) (P : Sample X Y τ) (x) : diag (fun i c => f i c (P.pt x i c)) ∈ Legs.sized Moderate ∧ 0 ≤ v (𝔓.value f (P.pt x)) := by
  obtain ⟨T, -, d⟩ := h.1.map₂ (fun (f : _ → ℂ) v => f v) (T := .univ) ⟨_, le_top, P.depends x⟩ le_top le_top
  have l ε (p : 0 < ε) : ∀ᶠ i in τ.𝒰, ∀ c, ‖f i c (P.pt x i c)‖ ≤ Real.exp (ε * τ.N i) := (h.2 ε p).mono fun _ h c => (h c).elim fun _ h => h.2 _ ▸ (h.1.le _).trans (by simp [mul_comm])
  exact ⟨Legs.sized_mono (diag_mem d ⟨1, l _ (by simp)⟩), 𝔓.le_v_diag (c := 0) d (by simpa using l)⟩

theorem interpolate (𝔓 : Infinite τ γ E) {κ : Type} [Fintype κ] {x : κ → X} (h : Q.Nodes a x) (J) : ∃ u : κ → X → E,
    (∀ k, u k ∈ 𝔓.mark Q J a ⊓ whole X E ∧ Lies (𝔓.owner ⁻¹' Q.sample.legs) (u k)) ∧ (∀ w ∈ 𝔓.mark Q J a, ∀ y, w y = ∑ k, u k y * w (x k)) ∧
      ∀ (U : Region X) t f, 𝔓.owner ⁻¹' Q.sample.legs ⊆ U.sites → 𝔓.IsFamily U t f → ∀ w ∈ 𝔓.mark Q J (a - t • 1), ∀ y,
        𝔓.value f (Q.sample.pt y) * w y = ∑ k, u k y * (𝔓.value f (Q.sample.pt (x k)) * w (x k)) := by
  obtain ⟨g, h⟩ := h.exists_forms J
  have holds k : Q.Holds J a (g k) := ⟨1, (h _ (by simp)).mono fun _ h => h.1 k⟩
  have key {b} (f : ∀ i : τ, SiteConfiguration i → Y.sphere → ℂ) (m : ∀ x, diag (fun i c => f i c (Q.sample.pt x i c)) ∈ Legs.sized Moderate) (off : ∀ i j c, f i (extend Q.legs j c) = f i c)
      (deg : ∀ᶠ i in τ.𝒰, ∀ c, ∃ g ∈ Y.deg (τ.N i • (a - b)), ∀ v, Y.ev v g = f i c v) {w} (i : w ∈ 𝔓.mark Q J b) y :
      𝔓.value f (Q.sample.pt y) * w y = ∑ k, 𝔓.vector Q (g k) y * (𝔓.value f (Q.sample.pt (x k)) * w (x k)) := by
    refine span_induction ?_ (by simp) (by simp +contextual [mul_add, sum_add_distrib]) (by simp +contextual [← mul_assoc, sum_mul]) i
    rintro _ ⟨u, k, c, rfl⟩
    have n x := Legs.mul_mem (m x) (Legs.sized_mono (k.mem x)) (R := Moderate) RingClosed.mul
    suffices 𝔓.value f (Q.sample.pt y) * 𝔓.vector Q u y = ∑ k, 𝔓.vector Q (g k) y * (𝔓.value f (Q.sample.pt (x k)) * 𝔓.vector Q u (x k)) by simp only [← mul_assoc, this, sum_mul]
    simp only [value, vector, ← 𝔓.op_mul (m _) (k.mem _), ← 𝔓.op_mul ((holds _).mem _) (n _)]
    rw [← 𝔓.legs.op_sum fun k _ => Legs.mul_mem (Legs.sized_mono ((holds k).mem _)) (n _) RingClosed.mul]
    simp only [diag_eq Q.legs, off, Grid.sample_pt, extend_comp Q.legs.injective, ← vary_const]
    simp only [vary_mul, Pi.mul_apply, off, implies_true, ← map_sum]
    refine congrArg _ (Legs.mk_eq.2 ?_)
    filter_upwards [h 1 one_pos, deg, k.choose_spec] with i h deg k
    congr! 5 with c; ext j n
    obtain ⟨p, m, e⟩ := deg c
    simpa [← e, Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply, Grid.table, mul_comm (Y.ev _ (g ..))] using
      congr(Y.ev (Q.pt y i j) $(h.2 (p * u i n) (Ideal.mul_mem_left _ _ (k n).1) (by simpa only [← smul_add, sub_add_cancel] using Locus.mul_mem m (k n).2.1))).symm
  refine ⟨(𝔓.vector Q <| g ·), fun k => ⟨⟨mem_mark (holds k) 1 (by simp), fun _ => 𝔓.le_v (c := 0) _ fun _ e ε l =>
      ((h ε l).and e).mono fun _ ⟨h, _, _, e⟩ => e ▸ ((h.1 ..).2.2 _).trans (by simp)⟩, _, le_rfl, countable _, fun _ e => funext fun x => (𝔓.legs_lie ((holds k).mem x)).fixed e⟩,
    fun w i y => ?_, fun U t f l F w => key f (F.mem _ · |>.1) (fun i j c => ?_) ((F.2 1 one_pos).mono fun _ h c => (h c).imp fun _ h => ⟨by simpa [Pi.smul_def] using h.1.mem, h.2⟩)⟩
  · simpa [value, show diag (τ := τ) (fun _ _ => 1) = 1 from diag.map_one] using
      key 1 (fun _ => (Legs.ring Moderate).one_mem) (fun _ _ _ => rfl) (.of_forall fun _ _ => ⟨1, by simp [Locus.one_mem]⟩) i y
  obtain ⟨T, out, d⟩ := F.1
  exact d i fun s m => extend_apply' _ _ _ fun ⟨j, e⟩ => let ⟨n, (k : _ = s)⟩ := (𝔓.fibre s).2; @out n (by simpa [k]) (l (by simp [k, ← e]))

theorem saturated_mark (h : Q.Sees) : Saturated (𝔓.mark Q J a) := by
  obtain ⟨κ, _, x, h⟩ := h a
  obtain ⟨u, m, e, -⟩ := 𝔓.interpolate h J
  convert (saturated_bot_pi_field (ι := X) (E := E)).comap (.id - ∑ k, .mulLeft _ (u k) ∘ₗ .funLeft _ E fun _ => x k)
  refine Submodule.ext fun w => .trans ?_ (show w = ∑ k, (u k · * w (x k)) ↔ _ by simp [sub_eq_zero]; rfl)
  exact ⟨fun i => funext (by simpa using e w i), fun e => e ▸ sum_mem fun k _ => mul_mem_mark (m k).1.1 _⟩

theorem embeds (h : Q.Sees) (m : D ∈ Y.bounded) : Embeds E ↥(𝔓.mark Q J D.1 ⊓ 𝔓.integral Q.sample D) := by
  obtain ⟨κ, _, x, h⟩ := h D.1
  obtain ⟨u, -, e, -⟩ := 𝔓.interpolate h J
  obtain ⟨t, b, l⟩ := (eventually_below m (degree_mem D.1) rfl).exists
  have int {w} (h : w ∈ 𝔓.integral Q.sample D) : op (𝔓.π t) • w ∈ whole X E := (𝔓.space Q.sample).varpi (small_varpi t).mem.1 w l ▸
    mem_integral.1 h D.1 _ (((small_varpi t).mono (by simpa using b.le)).mem (sub_mem (degree_mem _) m))
  exact ⟨κ, inferInstance, ⟨⟨fun w k => .mk _ (int w.2.2 (x k)), fun _ _ => by ext; simp⟩, fun c w => funext fun _ => 𝒪.ext ((𝔓.commute_power _ _).symm.right_comm _)⟩,
    fun w w' eq => Subtype.ext (funext fun y => (e _ w.2.1 y).trans (.trans (sum_congr rfl fun k _ => congrArg _ ((𝔓.within _).unit.mul_left_injective congr(($eq k : E)))) (e _ w'.2.1 y).symm))⟩

variable {α ν : Type} [Fintype α]

variable (𝔓) in
def row (c : α → F) : (α → X → E) →ₗ[(𝒪 E)ᵐᵒᵖ] X → E := ∑ a, Module.toModuleEnd _ _ (𝔓.coef (op (c a))) ∘ₗ .proj a

theorem row_apply (c : α → F) (w : α → X → E) : 𝔓.row c w = ∑ a, 𝔓.coef (op (c a)) • w a := LinearMap.sum_apply ..

variable (𝔓 Q) in
def sol (I : ν → τ → Ideal A) (c : ν → α → F) (D : MetrisedLineBundle σ ι) : Submodule (𝒪 E)ᵐᵒᵖ (α → X → E) :=
  (.pi .univ fun _ => 𝔓.mark Q ⊤ D.1 ⊓ 𝔓.integral Q.sample D) ⊓ ⨅ j, (𝔓.mark Q (I j) D.1).comap (𝔓.row (c j))

variable {I : ν → τ → Ideal A} {c : ν → α → F}

theorem mem_sol {w} : w ∈ 𝔓.sol Q I c D ↔ (∀ a, w a ∈ 𝔓.mark Q ⊤ D.1 ∧ w a ∈ 𝔓.integral Q.sample D) ∧ ∀ j, 𝔓.row (c j) w ∈ 𝔓.mark Q (I j) D.1 := by simp [sol]

theorem stable_sol : ((𝔓.space Q.sample).pi α).Stable (Y.singles τ) (𝔓.sol Q I c) := ⟨And.left, fun m D w h => have h := mem_sol.1 h
  mem_sol.2 ⟨fun a => ⟨stable_mark.mem m D _ (h.1 a).1, stable_integral.mem m D _ (h.1 a).2⟩, fun j => by
    simpa only [row_apply, map_sum, Space.comm, Space.pi_form] using stable_mark.mem m D _ (h.2 j)⟩⟩

theorem fixed_sol {e : Site ↪ Site} (l : ∀ j a, Lies (Set.range e)ᶜ (c j a)) : 𝔓.Fixed e (𝔓.sol Q I c) := fun t D w h => have h := mem_sol.1 h
  mem_sol.2 ⟨fun a => ⟨coef_mem_mark _ (h.1 a).1, mem_integral.2 fun b f m x =>
    ((integers E).mul_mem (𝔓.const _) (mem_integral.1 (h.1 a).2 b f m x)).trans_eq (congrArg v ((𝔓.commute ..).symm.left_comm _))⟩, fun j => by
      have k a : Commute (𝔓.consts e t) (𝔓.coef (op (c j a))) := ((𝔓.consts_lie e t).apart (𝔓.coef_lie (l j a)) disjoint_compl_right).commute
      exact Set.mem_of_eq_of_mem (y := 𝔓.consts e t • 𝔓.row (c j) w) (by simp [row_apply, smul_sum, smul_smul, (k _).eq]) (coef_mem_mark _ (h.2 j))⟩

theorem embeds_sol (h : Q.Sees) (D) (m : D ∈ Y.bounded) : Embeds E (𝔓.sol Q I c D) :=
  (Embeds.pi fun _ : α => embeds h m).of (.pi fun a => (LinearMap.proj a).restrict fun _ i => (mem_sol.1 i).1 a) fun _ _ e => Subtype.ext (funext fun a => congr(($e a).1))

end Infinite
end Arakelov.Current
