import Gln.GaussianModel.Cohomology.CommutingProjectors.Frequency
import Gln.GaussianModel.Cohomology.CommutingProjectors.Completeness
noncomputable section
namespace GaussianCohomology.Spin
open Set Function Filter Topology MeasureTheory GaussianFoundations.Laurent

structure Trial where
  sign : Bool
  (a b l : Frame)
  (i j : ℕ)

def Sep (a : Frame) (i : ℕ) (b : Frame) (j : ℕ) : Prop := a ⫫ b ∨ a = b ∧ i ≠ j

namespace Trial
variable (t t' : Trial) (σ : Bool) (a b : Frame) (γ : Sym)

def Valid : Prop := t.a ⫫ t.b ∧ t.l ⫫ t.a ∧ t.l ⫫ t.b
def Avoids (i : ℕ) : Prop := t.l ⫫ a ∧ Sep t.a t.i a i ∧ Sep t.b t.j a i
def AreCompatible : Prop := t.l ⫫ t'.l ∧ (t.Avoids t'.a t'.i ∧ t.Avoids t'.b t'.j) ∧ t'.Avoids t.a t.i ∧ t'.Avoids t.b t.j
def ComparesWithSign : Prop := t.Valid ∧ t.sign = σ ∧ (t.a = a ∧ t.b = b ∨ t.a = b ∧ t.b = a)
def copy : Trial := ⟨t.sign, γ • t.a, γ • t.b, γ • t.l, t.i, t.j⟩

def fresh : Filter Frame := ⨅ a : Frame, 𝓟 {l | l ⫫ a}

instance : fresh.NeBot := by
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {s} f => ?_
  have := f.to_subtype
  obtain ⟨l, h⟩ := Frame.exists_fresh ((↑) : s → Frame)
  exact ⟨l, by simpa using Frame.apart_pi.1 h⟩

def far : Filter Trial := (fresh ×ˢ atTop).map fun p => ⟨σ, a, b, p.1, p.2, p.2⟩

instance : (far σ a b).NeBot := by unfold far; infer_instance

variable {t t' σ a b γ}

theorem AreCompatible.symm (h : t.AreCompatible t') : t'.AreCompatible t := ⟨h.1.symm, h.2.2, h.2.1⟩
theorem ComparesWithSign.symm (h : t.ComparesWithSign σ a b) : t.ComparesWithSign σ b a := ⟨h.1, h.2.1, h.2.2.symm⟩

theorem far_spec {α} [MulAction Sym α] [Nominal α] (x : α) (n : ℕ) : ∀ᶠ t in far σ a b, t.sign = σ ∧ t.a = a ∧ t.b = b ∧ t.l ⫫ x ∧ t.i ≠ n ∧ t.j ≠ n := by
  obtain ⟨c, -, k⟩ := (Frame.exists_fresh x).choose_spec.symm.exists_frame
  refine (Eventually.prod_mk (la := fresh) (pa := (· ⫫ c)) (mem_iInf_of_mem c (mem_principal_self _)) (eventually_ne_atTop n)).mono fun p h => ?_
  exact ⟨rfl, rfl, rfl, p.1.lies.apart k (by simpa [Frame.apart_frame, disjoint_range_iff] using h.1), h.2, h.2⟩

theorem far_on (h : a ⫫ b) : ∀ᶠ t in far σ a b, t.ComparesWithSign σ a b := (far_spec (a, b) 0).mono (by simp +contextual [ComparesWithSign, Valid, h])

theorem eventually_far_ok_of_apart {ι : Type} {c : ι → Frame} (p : Pairwise (c · ⫫ c ·)) {i j} (h : t.ComparesWithSign σ (c i) (c j)) (σ' i' j') : ∀ᶠ t' in far σ' (c i') (c j'), 
    t.l ⫫ c i' → t.l ⫫ c j' → t.AreCompatible t' := by
  have s i j {m n} (k : m ≠ n) : Sep (c i) m (c j) n := (ne_or_eq i j).imp (p ·) (⟨congrArg c ·, k⟩)
  filter_upwards [far_spec (t.l, t.a) t.i, far_spec t.b t.j] with t' ⟨_, a, b, l, m, n⟩ ⟨_, _, _, l', m', n'⟩ x y
  rw [apart_prod] at l
  refine ⟨l.1.symm, ⟨⟨a ▸ x, ?_⟩, b ▸ y, ?_⟩, ⟨l.2, ?_⟩, l', ?_⟩ <;> rcases h.2.2 with e | e <;> simp [e, a, b, s, m, n, m', n', m.symm, n.symm, m'.symm, n'.symm]

theorem ComparesWithSign.far (h : t.ComparesWithSign σ a b) (σ') : ∀ᶠ t' in far σ' a b, t.AreCompatible t' := by
  obtain ⟨p, x, y⟩ : a ⫫ b ∧ t.l ⫫ a ∧ t.l ⫫ b := by have := h.1; grind [Valid, ComparesWithSign, Apart.symm]
  exact (eventually_far_ok_of_apart (c := ![a, b]) (by simp [Pairwise, Fin.forall_fin_two, p, p.symm]) (i := 0) (j := 1) h σ' 0 1).mono fun _ h => h x y

theorem exists_pairwise_forall_of_eventually {ι : Type} [Finite ι] (F : ι → Filter Trial) [∀ i, (F i).NeBot] {p : ι → Trial → Prop} (h : ∀ i, ∀ᶠ t in F i, p i t)
    (k : ∀ i t, p i t → ∀ j, ∀ᶠ t' in F j, t.AreCompatible t') : ∃ t : ι → Trial, Pairwise (AreCompatible on t) ∧ ∀ i, p i (t i) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ t : ι → Trial, (∀ i ∈ s, ∀ j, i ≠ j → (t j).AreCompatible (t i)) ∧ ∀ i, p i (t i) from
    (this .univ).imp fun t h => ⟨fun i j n => h.1 j (by simp) i n.symm, h.2⟩
  intro s
  induction s using Finset.induction with
  | empty => choose t e using fun i => (h i).exists; exact ⟨t, by simp, e⟩
  | insert i s _ e =>
    obtain ⟨t, a, b⟩ := e
    obtain ⟨t', c, d⟩ := ((h i).and (eventually_all.2 fun j => k j _ (b j) i)).exists
    exact ⟨update t i t', by grind [AreCompatible.symm], by grind⟩

end Trial
open Trial

structure Trials (R : Type) [OpField R] (κ d : ℝ) where
  op : Trial → R
  loc : Frame → ℕ → Set R
  nonneg : 0 ≤ d
  smul (γ : Sym) {t : Trial} : t.Valid → γ • op t = op (t.copy γ)
  apart {a i x} {b : Frame} : x ∈ loc a i → a ⫫ b → x ⫫ b
  commute_apart {a i x} {y : R} : x ∈ loc a i → a ⫫ y → Commute y x
  commute_loc {a i j x y} : x ∈ loc a i → y ∈ loc a j → i ≠ j → Commute y x
  commute_op {t : Trial} {y : R} : t.Valid → (∀ x ∈ loc t.a t.i, Commute y x) → (∀ x ∈ loc t.b t.j, Commute y x) → t.l ⫫ y → Commute y (op t)
  splits {ι : Type} [Finite ι] {t : ι → Trial} : (∀ i, (t i).Valid) → Pairwise (AreCompatible on t) → Splittable (op ∘ t)
  pair {t t' : Trial} {σ σ' a b} : t.ComparesWithSign σ a b → t'.ComparesWithSign σ' a b → t.AreCompatible t' → corr 1 [op t, op t'] = sg σ * sg σ' * (κ ^ 2 * d)
  cycle {n} {t : Fin (n + 2) → Trial} : Pairwise (fun i j => (t i).a ⫫ (t j).a) → Pairwise (AreCompatible on t) →
    (∀ i, (t i).Valid ∧ (t i).sign ∧ (t i).b = (t (i + 1)).a) → corr 1 (.ofFn (op ∘ t)) = κ ^ (n + 2) * d

namespace Trials
variable {R : Type} [OpField R] {κ d δ : ℝ} (S : Trials R κ d) {a b c : Frame} {n n' : ℕ} {u u' : Label R ℝ} {x : R}

structure Run (a b : Frame) (δ : ℝ) (t : Bool × Fin n → Trial) (u : Label R ℝ) : Prop where
  pos : 0 < δ
  many : 1 ≤ n * δ ^ 2
  ok : Pairwise (AreCompatible on t)
  edge (i) : (t i).ComparesWithSign i.1 a b
  eq : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Label R Ω) (A : _) (h : Splits P A (S.op ∘ t)), h.label true (true, ·) = u

theorem exists_many (p : 0 < δ) : ∃ n : ℕ, 1 ≤ n * δ ^ 2 := by simpa using Archimedean.arch 1 (sq_pos_of_pos p)

theorem exists_run (ab : a ⫫ b) (p : 0 < δ) {q : Trial → Prop} (h : ∀ σ, ∀ᶠ t in far σ a b, q t) :
    ∃ (n : ℕ) (t : Bool × Fin n → Trial) (u : _), S.Run a b δ t u ∧ ∀ i, q (t i) := by
  obtain ⟨n, l⟩ := exists_many p
  obtain ⟨t, o, k⟩ := exists_pairwise_forall_of_eventually (fun i : Bool × Fin n => far i.1 a b) (fun i => (far_on ab).and (h i.1)) fun _ _ h _ => h.1.far _
  obtain ⟨_, _, P, A, s, -⟩ := S.splits (fun i => (k i).1.1) o 1 (by simp) (by simp)
  exact ⟨n, t, _, ⟨p, l, o, fun i => (k i).1, _, _, P, A, s, rfl⟩, fun i => (k i).2⟩

variable {S} {t : Bool × Fin n → Trial} {t' : Bool × Fin n' → Trial}

theorem Run.same (r : S.Run a b δ t u) (r' : S.Run a b δ t u') (c : ∀ i, Commute x (S.op (t i))) : gap x u u' ≤ 2 * δ := by
  obtain ⟨_, _, _, _, h, rfl⟩ := r.eq
  obtain ⟨_, _, _, _, h', rfl⟩ := r'.eq
  exact h.gap_run h' (fun i j n => S.pair (r.edge i) (r.edge j) (r.ok n)) (by have := S.nonneg; positivity) r.pos r.many c

theorem Run.near (ab : a ⫫ b) (r : S.Run a b δ t u) (r' : S.Run a b δ t' u') : gap 1 u u' ≤ 10 * δ := by
  obtain ⟨m, s, v, k, o⟩ := S.exists_run ab r.pos fun σ => (eventually_all.2 fun i => (r.edge i).far σ).and (eventually_all.2 fun i => (r'.edge i).far σ)
  have half {n} {t : Bool × Fin n → Trial} {u} (r : S.Run a b δ t u) (o : ∀ j i, (t i).AreCompatible (s j)) : gap 1 u v ≤ 5 * δ := by
    have e : ∀ i, (Sum.elim t s i).ComparesWithSign (i.elim (·.1) (·.1)) a b := Sum.forall.2 ⟨r.edge, k.edge⟩
    have p : Pairwise (AreCompatible on Sum.elim t s) := by
      rintro (i | i) (j | j) n
      exacts [r.ok (by simpa using n), o j i, (o i j).symm, k.ok (by simpa using n)]
    obtain ⟨_, _, P, A, h, -⟩ := S.splits (fun i => (e i).1) p 1 (by simp) (by simp)
    have x : gap 1 u (h.label true fun i => .inl (true, i)) ≤ _ := r.same { r with eq := ⟨_, _, _, _, h.comp Sum.inl_injective, rfl⟩ } (by simp)
    have z : gap 1 (h.label true fun i => .inr (true, i)) v ≤ _ := Run.same { k with eq := ⟨_, _, _, _, h.comp Sum.inr_injective, rfl⟩ } k (by simp)
    have y := h.gap_le _ (fun i j n => S.pair (e i) (e j) (p n)) (by have := S.nonneg; positivity) r.pos (σ := true) (σ' := true) (fun i => .inl (true, i))
      (fun i => .inr (true, i)) (by simp [Injective]) (by simp [Injective]) (by simp) (by simp) (by simp) r.many k.many
    exact ((gap_left _).trans (add_le_add x ((gap_left _).trans (add_le_add y z)))).trans (by linarith)
  grw [gap_left v, gap_comm (u := v), half r fun j => (o j).1, half r' fun j => (o j).2]; linarith

variable (S)

theorem exists_label (a b : Frame) : ∃ g, Small g ∧ (a ⫫ b → ∀ {n δ u} {t : Bool × Fin n → Trial}, S.Run a b δ t u → gap 1 u g ≤ 10 * δ) := by
  by_cases ab : a ⫫ b; swap; · exact ⟨.const R 0, by simp [Small], (absurd · ab)⟩
  choose n t u r _ using fun k : ℕ => S.exists_run ab (δ := 2⁻¹ ^ k) (by positivity) fun _ => far_on ab |>.mono fun _ _ => trivial
  have mono {n δ δ' u} {t : Bool × Fin n → Trial} (r : S.Run a b δ t u) (l : δ ≤ δ') : S.Run a b δ' t u :=
    { r with pos := r.pos.trans_le l, many := r.many.trans (by have := r.pos; gcongr) }
  obtain ⟨g, s, l⟩ := exists_limit u <| .of_nonneg_of_le (fun _ => gap_nonneg)
    (fun k => (r k).near ab (mono (r (k + 1)) (pow_le_pow_of_le_one (by simp) (by norm_num) (by simp)))) ((summable_geometric_of_lt_one (by simp) (by norm_num)).mul_left _)
  refine ⟨g, s, fun _ _ δ _ _ h => ge_of_tendsto (by simpa using l.const_add (10 * δ)) ?_⟩
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)).eventually_le_const h.pos] with k l
  grw [gap_left (u k), h.near ab (mono (r k) l)]

def g (a b : Frame) : Label R ℝ := (S.exists_label a b).choose

theorem small (a b) : Small (S.g a b) := (S.exists_label a b).choose_spec.1

variable {S} in
theorem Run.gap_le (ab : a ⫫ b) (r : S.Run a b δ t u) : gap 1 u (S.g a b) ≤ 10 * δ := (S.exists_label a b).choose_spec.2 ab r

theorem le_zero {x : ℝ} (C : ℝ) (h : ∀ δ > 0, x ≤ C * δ) : x ≤ 0 :=
  ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul C).tendsto 0)) (eventually_nhdsWithin_of_forall h)

theorem g_comm (ab : a ⫫ b) : S.g a b = S.g b a := eq_of_gap (S.small ..) (S.small ..) <| le_zero 20 fun δ p => by
  obtain ⟨n, t, u, r, -⟩ := S.exists_run ab p fun _ => eventually_true _
  grw [gap_left u, gap_comm, r.gap_le ab, Run.gap_le ab.symm { r with edge i := (r.edge i).symm }]; linarith

theorem smul_g (γ : Sym) (ab : a ⫫ b) : γ • S.g a b = S.g (γ • a) (γ • b) := eq_of_gap (S.small a b) (S.small ..) <| le_zero 20 fun δ p => by
  obtain ⟨n, t, u, r, -⟩ := S.exists_run ab p fun _ => eventually_true _
  have r' : S.Run (γ • a) (γ • b) δ (fun i => (t i).copy γ) (γ • u) := by
    obtain ⟨_, _, P, A, h, rfl⟩ := r.eq
    exact ⟨p, r.many, fun i j n => by simpa [onFun, AreCompatible, Avoids, Sep, Trial.copy] using r.ok n, fun i => by simpa [ComparesWithSign, Valid, Trial.copy] using r.edge i,
      _, _, γ • P, A, by simpa only [comp_apply, S.smul γ (r.edge _).1] using! h.smul γ, (Label.smul_map _).symm⟩
  grw [gap_left (γ • u), gap_smul, gap_comm, r.gap_le ab, r'.gap_le (ab.smul γ)]; linarith

theorem commute_g (ab : a ⫫ b) (h : ∀ σ, ∀ᶠ t in far σ a b, Commute x (S.op t)) : ∀ B, Commute x (S.g a b B) :=
  commute_of_gap (S.small ..) <| le_zero 22 fun δ p => by
    obtain ⟨n, t, u, r, c⟩ := S.exists_run ab p h
    grw [gap_left u, gap_right (x := x) u, gap_comm, r.gap_le ab, r.same r c]; linarith

theorem commute_sep {i j y} (m : x ∈ S.loc a i) (k : y ∈ S.loc b j) : Sep a i b j → Commute y x
  | .inl h => S.commute_apart m (S.apart k h.symm).symm
  | .inr ⟨e, n⟩ => S.commute_loc m (e ▸ k) n

theorem loc_g {i} (ab : a ⫫ b) (m : x ∈ S.loc c i) (p : a ⫫ c ∨ a = c) (q : b ⫫ c) : ∀ B, Commute x (S.g a b B) :=
  S.commute_g ab fun _ => ((far_spec x i).and (far_on ab)).mono fun t ⟨h, o⟩ =>
    S.commute_op o.1 (fun _ k => S.commute_sep k m (by grind [Sep])) (fun _ k => S.commute_sep k m (by grind [Sep])) h.2.2.2.1

theorem g_g (ab : a ⫫ b) (ac : a ⫫ c) (bc : b ⫫ c) : (S.g a b).Commute (S.g a c) := fun B =>
  S.commute_g ac fun _ => ((far_spec (S.g a b B) 0).and (far_on ac)).mono fun t ⟨h, o⟩ =>
    S.commute_op o.1 (fun _ k => (S.loc_g ab k (by grind) (by grind [Apart.symm]) B).symm) (fun _ k => (S.loc_g ab k (by grind) (by grind) B).symm) h.2.2.2.1

end Trials
end GaussianCohomology.Spin
