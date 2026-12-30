import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
attribute [-simp] coe_units_inv
variable {p n : ℕ} {K Q : Type} [Field K] [NumberField K] [CommGroup Q] {S : Set (Pl K)}

scoped macro "cts" "[" h:term,* "]" : tactic => `(tactic| repeat' with_reducible first
  | exact continuous_const | exact continuous_id' | apply Continuous.fun_mul | apply Continuous.matrix_mul | apply Continuous.fun_add | apply Continuous.fun_sub
  | apply Continuous.fun_inv | apply Continuous.fun_smul | apply Continuous.fst | apply Continuous.snd | apply Continuous.subtype_val
  | apply Continuous.comp' Units.continuous_val | apply Continuous.comp' (continuous_part _) $[| apply Continuous.comp' $h]*)

variable (n S) in
def eL : Mat K (n + 1) (n + 1) := diagonal fun i => if i = .last n then idem S else 0
variable (n S) in
def eH : Mat K (n + 1) (n + 1) := diagonal fun i => if i = .last n then 0 else idem S

variable {M M' : Mat K (n + 1) (n + 1)} {a b g : GA K (n + 1)} {t t' : Af K}

theorem eL_add_eH_eq_idem_smul_one : eL n S + eH n S = idem S • 1 := by simp [eL, eH, smul_one_eq_diagonal, ite_add_ite]
@[simp] theorem eL_mul_self : eL n S * eL n S = eL n S := by simp +contextual [eL, idem_sq]
@[simp] theorem eH_mul_self : eH n S * eH n S = eH n S := by simp +contextual [eH, idem_sq]
@[simp] theorem eL_mul_eH_eq_zero : eL n S * eH n S = 0 := by simp +contextual [eL, eH]
@[simp] theorem idem_smul_eL : idem S • eL n S = eL n S := by rw [← mul_smul_one, ← eL_add_eH_eq_idem_smul_one]; simp [mul_add]
@[simp] theorem idem_smul_eH : idem S • eH n S = eH n S := by rw [← smul_one_mul, ← eL_add_eH_eq_idem_smul_one]; simp [add_mul]

theorem eL_mul_mul_eL_eq_smul (M) : eL n S * M * eL n S = M (.last n) (.last n) • eL n S := by
  ext i j : 1
  obtain a | a := ne_or_eq i (.last n); simp [eL, diagonal_apply, a]
  by_cases b : .last n = j <;> simp [eL, diagonal_apply, eq_comm (a := j), a, b]
  linear_combination M j j * idem_sq S

theorem smul_eL_eq_iff : t • eL n S = t' • eL n S ↔ ∀ v ∈ S, ev v t = ev v t' := by
  refine ⟨fun h v m => by simpa [eL, ev_idem, m] using congrArg (ev v) (congrFun₂ h (.last n) (.last n)), fun h => ?_⟩
  rw [← idem_smul_eL, smul_smul, smul_smul]
  exact congrArg (· • _) (ev_ext fun v => by by_cases m : v ∈ S <;> simp [ev_idem, m, h])

theorem eL_mul_eq_of_rel (h : Tr.Rel S M g) : eL n S * M = eL n S * g.val := by rw [← idem_smul_eL, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm, h, mul_smul_comm]
theorem mul_eH_eq_of_rel (h : Tr.Rel S M g) : M * eH n S = g.val * eH n S := by rw [← idem_smul_eH, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, h, smul_mul_assoc]
theorem rel_part (g : GA K (n + 1)) : Tr.Rel S (part S g).val g := part_eq_iff.1 (by simp [part_part])

variable (n S) in
def dm : Af K →* Mat K (n + 1) (n + 1) := ⟨⟨fun t => 1 + (t - 1) • eL n S, by simp⟩, fun _ _ => by simp [add_mul, mul_add]; module⟩
variable (n S) in
def dU : (Af K)ˣ →* GA K (n + 1) := Units.map (dm n S)

theorem dm_eq_one_add_smul (t) : dm n S t = 1 + (t - 1) • eL n S := rfl
@[simp] theorem val_diagonalUnit₂ (h) : (dU n S h).val = dm n S h.val := rfl
@[simp] theorem eL_mul_dm_eq_smul : eL n S * dm n S t = t • eL n S := by simp [dm_eq_one_add_smul, mul_add]; module
@[simp] theorem dm_mul_eH : dm n S t * eH n S = eH n S := by simp [dm_eq_one_add_smul, add_mul]

theorem dm_eq_diagonal (t) : dm n S t = diagonal fun i => if i = .last n then 1 + idem S * (t - 1) else 1 := by
  rw [dm_eq_one_add_smul, eL, ← diagonal_one, ← diagonal_smul, diagonal_add]
  exact congrArg _ (funext fun i => by by_cases h : i = .last n <;> simp [h, mul_comm])

theorem dU_det_eq_part_levi (h : GA K 1) : dU n S h.det = part S (levi (1, h)) := by
  apply block_ext <;> simp [dm_eq_diagonal, val_part', diagonal_apply, one_apply, eq_comm (a := Fin.last n)]

theorem part_diagonalUnit (h) : part S (dU n S h) = dU n S h := Units.ext (by simp [val_part', dm_eq_one_add_smul, smul_comm (idem S)])
theorem dU_mem_lat (h) : dU n S h ∈ lat p _ S := part_diagonalUnit h ▸ Lat.part_mem _

variable (S) in
def Tri (M : Mat K (n + 1) (n + 1)) : Prop := eL n S * M * eH n S = 0

theorem Tri.of_eq (h : eL n S * M = t • eL n S) : Tri S M := by simp [Tri, h]
theorem Tri.eq (h : Tri S M) : eL n S * M = M (.last n) (.last n) • eL n S := by
  have := congrArg (eL n S * M * ·) (eL_add_eH_eq_idem_smul_one (S := S))
  rwa [mul_add, h, add_zero, eL_mul_mul_eL_eq_smul, mul_smul_one, ← smul_mul_assoc, idem_smul_eL, eq_comm] at this
theorem Tri.mul (h : Tri S M) (k : Tri S M') : Tri S (M * M') := by rw [Tri, ← mul_assoc, h.eq, smul_mul_assoc, smul_mul_assoc, k, smul_zero]
theorem Tri.rel (h : Tri S M) (k : Tr.Rel S M g) : Tri S g.val := by rwa [Tri, ← eL_mul_eq_of_rel k]

theorem row_inv {h : (Af K)ˣ} (e : eL n S * g.val = h.val • eL n S) : eL n S * g⁻¹.val = h⁻¹.val • eL n S := by
  simp [Units.mul_inv_eq_iff_eq_mul, e, smul_smul]

theorem exists_adele (fin : S.Finite) : ∃ ι : (∀ v : S, v.1.adicCompletion K) → Af K, Continuous ι ∧ ∀ c v, ev v (ι c) = if h : v ∈ S then c ⟨v, h⟩ else 1 :=
  Tr.exists_extend fin _ (fun v => by split_ifs with h; exacts [continuous_apply (⟨v, h⟩ : S), continuous_const]) fun _ _ h => dif_neg h

theorem exists_idele (fin : S.Finite) (c : ∀ v : S, v.1.adicCompletion K) (ne : ∀ v, c v ≠ 0) : ∃ h : (Af K)ˣ, ∀ v, c v = ev v.1 h.val := by
  obtain ⟨ι, -, e⟩ := exists_adele fin
  exact ⟨.mkOfMulEqOne (ι c) (ι c⁻¹) (ev_ext fun v => by by_cases m : v ∈ S <;> simp [e, m, ne]), by simp +contextual [e]⟩

theorem Tri.unit (fin : S.Finite) (h : Tri S M) (ne : ∀ v : S, ev v.1 (M (.last n) (.last n)) ≠ 0) : ∃ h : (Af K)ˣ, eL n S * M = h.val • eL n S :=
  (exists_idele fin _ ne).imp fun _ e => h.eq.trans (smul_eL_eq_iff.2 fun v m => e ⟨v, m⟩)

theorem Tri.corner (fin : S.Finite) (h : Tri S g.val) : ∃ h : (Af K)ˣ, eL n S * g.val = h.val • eL n S := h.unit fin fun v z => by
  have := congrArg (· * g⁻¹.val * eL n S) h.eq
  simp only [Units.mul_inv_cancel_right, eL_mul_self, smul_mul_assoc, eL_mul_mul_eL_eq_smul, smul_smul] at this
  simpa [z] using smul_eL_eq_iff.1 ((one_smul _ _).trans this) v v.2

theorem Tri.inv (fin : S.Finite) (h : Tri S g.val) : Tri S g⁻¹.val := (h.corner fin).elim fun _ e => .of_eq (row_inv e)

theorem isClosed_tri : IsClosed {g : GA K (n + 1) | Tri S g.val} := isClosed_eq (by cts []) continuous_const

variable (S) in
def SameFirstColumns (M : Mat K (n + 1) (n + 1)) (b : GA K (n + 1)) : Prop := M * eH n S = b.val * eH n S

theorem SameFirstColumns.left (h : SameFirstColumns S M b) (g : GA K (n + 1)) : SameFirstColumns S (g.val * M) (g * b) := by rw [SameFirstColumns, mul_assoc, h, Units.val_mul, mul_assoc]
theorem SameFirstColumns.right (h : SameFirstColumns S M b) (k : Tri S g.val) : SameFirstColumns S (M * g.val) (b * g) := by
  have := congrArg (· * (g.val * eH n S)) (eL_add_eH_eq_idem_smul_one (n := n) (S := S))
  rw [add_mul, ← mul_assoc, k, zero_add, smul_one_mul, ← mul_smul_comm, idem_smul_eH] at this
  rw [SameFirstColumns, Units.val_mul, mul_assoc, mul_assoc, ← this, ← mul_assoc, h, mul_assoc]
theorem SameFirstColumns.eq (h : SameFirstColumns S M b) : b⁻¹.val * M * eH n S = eH n S := by simpa [SameFirstColumns] using h.left b⁻¹
theorem SameFirstColumns.tri (h : SameFirstColumns S M b) : Tri S (b⁻¹.val * M) := by rw [Tri, mul_assoc, h.eq, eL_mul_eH_eq_zero]

theorem near_rel (fin : S.Finite) (h : Tr.Rel S M g) {V : GA K (n + 1) → Prop} (nh : ∀ᶠ k in 𝓝 1, V k) :
    ∀ᶠ M' in 𝓝 M, ∃ k, V k ∧ part S k = k ∧ Tr.Rel S M' (k * g) := by
  obtain ⟨L, c, rel⟩ := Tr.exists_lift (N := n + 1) fin
  rw [← (Tr.isOpen_invOn fin).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨M, h.invOn⟩, eventually_map]
  have : Tendsto (fun y => part S (L y * g⁻¹)) (𝓝 ⟨M, h.invOn⟩) (𝓝 1) :=
    Continuous.tendsto' (by cts [c]) _ _ (by simp [part_eq_iff.2 ((rel ⟨M, h.invOn⟩).symm.trans h)])
  exact (this.eventually nh).mono fun y k => ⟨_, k, by simp [part_part], (rel y).congr (by simp [part_part])⟩

theorem SameFirstColumns.near (fin : S.Finite) (h : SameFirstColumns S M b) {V : GA K (n + 1) → Prop} (nh : ∀ᶠ k in 𝓝 1, V k) :
    ∀ᶠ M' in 𝓝 M, ∃ k, V k ∧ part S k = k ∧ SameFirstColumns S M' (k * b) := by
  have : Tendsto (fun M' => b.val + (M' * eH n S - b.val * eH n S)) (𝓝 M) (𝓝 b.val) := Continuous.tendsto' (by cts []) _ _ (by rw [h]; simp)
  refine (this.eventually (near_rel fin rfl nh)).mono fun M' => .imp fun k h => ⟨h.1, h.2.1, .trans ?_ (mul_eH_eq_of_rel h.2.2)⟩
  simp [add_mul, sub_mul, mul_assoc]

theorem SameFirstColumns.invertible (h : SameFirstColumns S M b) {u : (Af K)ˣ} (e : eL n S * (b⁻¹.val * M) = u.val • eL n S) : ∃ g, Tr.Rel S M g := by
  suffices ∃ g, Tr.Rel S (b⁻¹.val * M) g from this.elim fun g r => ⟨b * g, by simpa using r.left b⟩
  have f := h.eq
  generalize b⁻¹.val * M = M at e f
  obtain ⟨g, hg⟩ := IsNilpotent.isUnit_one_add (r := eH n S * M * eL n S) ⟨2, by simp [pow_two, mul_assoc, show ∀ x, eL n S * (eH n S * x) = (0 : Mat K (n + 1) (n + 1)) by simp [← mul_assoc]]⟩
  refine ⟨dU n S u * g, ?_⟩
  have split (M : Mat K (n + 1) (n + 1)) : idem S • M = eL n S * M + eH n S * M * eL n S + eH n S * (M * eH n S) := by
    rw [add_assoc, ← mul_assoc, ← mul_add, eL_add_eH_eq_idem_smul_one, mul_smul_one, ← smul_mul_assoc, idem_smul_eH, ← add_mul, eL_add_eH_eq_idem_smul_one, smul_one_mul]
  rw [Tr.Rel, split, e, f]
  simp only [Units.val_mul, val_diagonalUnit₂, hg, mul_add, mul_one, ← mul_assoc, dm_mul_eH, eH_mul_self]
  rw [smul_add, ← mul_smul_comm, idem_smul_eL, dm_eq_one_add_smul, smul_add, ← eL_add_eH_eq_idem_smul_one, smul_comm, idem_smul_eL]; module

variable (p n S) (θ : (Af K)ˣ →* Q)

def hyperplaneStabiliser : Subgroup (GA K (n + 1)) where
  carrier := {g | g ∈ lat p _ S ∧ ∃ h, θ h = 1 ∧ eL n S * g.val = h.val • eL n S}
  one_mem' := ⟨one_mem _, 1, by simp⟩
  mul_mem' := fun ⟨l, h, t, e⟩ ⟨l', h', t', e'⟩ => ⟨mul_mem l l', h * h', by simp [t, t', ← mul_assoc, e, e', smul_smul]⟩
  inv_mem' := fun ⟨l, h, t, e⟩ => ⟨inv_mem l, h⁻¹, by simp [t], row_inv e⟩

def space : Set ((GA K (n + 1) ⧸ hyperplaneStabiliser p n S θ) × Mat K (n + 1) (n + 1)) := {z | ∃ a b : GA K (n + 1), a = z.1 ∧ SameFirstColumns S (z.2 * a.val) b}

variable {p n S θ}

theorem tri_of_mem_stb (h : g ∈ hyperplaneStabiliser p n S θ) : Tri S g.val := h.2.elim fun _ e => .of_eq e.2

theorem mem_space {z : (GA K (n + 1) ⧸ hyperplaneStabiliser p n S θ) × _} (e : a = z.1) : z ∈ space p n S θ ↔ ∃ b, SameFirstColumns S (z.2 * a.val) b :=
  ⟨fun ⟨a', b, e', h⟩ => ⟨b * (a'⁻¹ * a), by simpa [mul_assoc] using h.right (tri_of_mem_stb (QuotientGroup.eq.1 (e'.trans e.symm)))⟩, fun ⟨b, h⟩ => ⟨a, b, e, h⟩⟩

instance : SMul (GA K (n + 1) × GA K (n + 1)) (space p n S θ) := ⟨fun g z => ⟨(g.1 • z.1.1, g.2.val * z.1.2 * g.1⁻¹.val),
  let ⟨a, b, e, h⟩ := z.2; ⟨g.1 * a, g.2 * b, congrArg (g.1 • ·) e, by simpa [mul_assoc] using h.left g.2⟩⟩⟩

theorem val_smul (g : GA K (n + 1) × GA K (n + 1)) (z : space p n S θ) : (g • z).1 = (g.1 • z.1.1, g.2.val * z.1.2 * g.1⁻¹.val) := rfl

instance : MulAction (GA K (n + 1) × GA K (n + 1)) (space p n S θ) where
  one_smul _ := Subtype.ext (by simp [val_smul])
  mul_smul _ _ _ := Subtype.ext (by simp [val_smul, smul_smul, mul_assoc])

instance : ContinuousConstSMul (GA K (n + 1) × GA K (n + 1)) (space p n S θ) := ⟨fun g => continuous_induced_rng.2 (by
  simp only [Function.comp_def, val_smul]; apply Continuous.prodMk; cts [])⟩

variable (S) in
def IsLocalUnitOn (h : (Af K)ˣ) : Prop := ∀ v ∈ S, ‖ev v h.val‖ = 1

variable (S θ) in
structure IsTheta : Prop where
  fin : S.Finite
  smooth : IsLocallyConstant θ
  part : ∀ h, θ (part S h) = θ h
  surj : ∀ g, ∃ h, IsLocalUnitOn S h ∧ θ h = g

variable [Fact p.Prime] (hθ : IsTheta S θ)
include hθ

theorem IsTheta.near : ∀ᶠ g : GA K (n + 1) in 𝓝 1, Tri S g.val → g ∈ hyperplaneStabiliser p n S θ := by
  have : Tendsto (fun g : GA K (n + 1) => dm n S (g.val (.last n) (.last n))) (𝓝 1) (𝓝 1) :=
    Continuous.tendsto' (continuous_const.add (((Units.continuous_val.matrix_elem _ _).sub continuous_const).smul continuous_const)) _ _ (by simp)
  filter_upwards [this.eventually (near_rel (g := 1) hθ.fin rfl ((hθ.smooth.comp_continuous GeneralLinearGroup.continuous_det).eventually_eq 1)),
    Lat.isOpen.mem_nhds (lat p (n + 1) S).one_mem] with g ⟨k, t, _, r⟩ l tri
  refine ⟨l, k.det, by simpa using t, tri.eq.trans (smul_eL_eq_iff.2 fun v m => ?_)⟩
  rw [mul_one] at r
  rw [GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply, ← r.map m, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp [dm_eq_diagonal, ev_idem, m]

variable (p n) in
theorem IsTheta.exists_sec : ∃ s : GA K (n + 1) ⧸ hyperplaneStabiliser p n S θ → GA K (n + 1), Continuous s ∧ ∀ b, s b = b := by
  obtain ⟨σ, h⟩ := BorelIwasawa.tower.exists_sec (H := hyperplaneStabiliser p n S θ) (isClosed_of_closure_subset fun g m => by
    have t : Tendsto (fun x => x⁻¹ * g) (𝓝 g) (𝓝 1) := Continuous.tendsto' (by cts []) _ _ (by simp)
    obtain ⟨x, a, b⟩ := ((mem_closure_iff_frequently.1 m).and_eventually (t.eventually (hθ.near (p := p)))).exists
    simpa using mul_mem a (b ((tri_of_mem_stb (inv_mem a)).mul (closure_minimal (fun _ => tri_of_mem_stb) isClosed_tri m))))
  refine ⟨fun b => σ b.out, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (h.cont.congr fun a => ?_), fun b => (QuotientGroup.eq.2 (h.mem _)).trans b.out_eq⟩
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (hyperplaneStabiliser p n S θ) a
  simp [e, h.inv]

theorem IsTheta.isOpen : IsOpen (space p n S θ) := isOpen_iff_eventually.2 fun z m => by
  obtain ⟨s, c, e⟩ := hθ.exists_sec p n
  obtain ⟨b, h⟩ := (mem_space (e _)).1 m
  exact ((Continuous.tendsto (f := fun z : _ × Mat K (n + 1) (n + 1) => z.2 * (s z.1).val) (by cts [c]) z).eventually
    (h.near hθ.fin (eventually_true _))).mono fun z ⟨k, _, _, h⟩ => ⟨_, _, e _, h⟩

end ArtinAllFields.Zeta.Pol
