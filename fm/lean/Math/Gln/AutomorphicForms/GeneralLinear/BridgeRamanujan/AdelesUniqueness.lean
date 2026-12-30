import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open NumberField Filter Topology RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.AdelesUniqueness

variable {E T : Type} [Field E] [CommRing T] [TopologicalSpace T] {d : ℕ} {b : Fin d → E} {ι : E → T} {ε : T}

theorem cz (h : IsRing E) : CharZero E := by
  refine charZero_of_inj_zero fun n hn => ?_
  cases n with
  | zero => rfl
  | succ m =>
    obtain ⟨y, hy⟩ := h.unit m
    rw [nat_eq, hn, zero_mul] at hy
    exact absurd hy zero_ne_one

open scoped Classical in
theorem fd [CharZero E] (h : ∀ x, Box b 0 x) : FiniteDimensional ℚ E := by
  refine ⟨⟨Finset.univ.image b, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨M, m, -, e⟩ := h x
  rw [nat_eq, comb_eq] at e
  have hM : ((M + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M.succ_ne_zero
  rw [← Submodule.smul_mem_iff _ hM, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← zsmul_eq_mul]
  exact zsmul_mem (Submodule.subset_span (by simp)) _

theorem zero (h : IsAdeles b ι ε) : ι 0 = 0 := by
  have := h.map_add 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

def jj (h : IsAdeles b ι ε) : E × E →+* T where
  toFun p := ε * ι p.1 + (1 + -ε) * ι p.2
  map_one' := by
    have : ι 1 = 1 := h.map_one
    simp [this]
  map_zero' := by simp [zero h]
  map_add' p q := by
    have a : ∀ x y, ι (x + y) = ι x + ι y := h.map_add
    simp only [Prod.fst_add, Prod.snd_add, a]; ring
  map_mul' p q := by
    have a : ∀ x y, ι (x * y) = ι x * ι y := h.map_mul
    have i : ε * ε = ε := h.idem
    simp only [Prod.fst_mul, Prod.snd_mul, a]
    linear_combination (ι p.1 * ι q.2 + ι p.2 * ι q.1 - ι p.1 * ι q.1 - ι p.2 * ι q.2) * i

theorem mem (h : IsAdeles b ι ε) (S : Set (E × E)) : S ∈ comap (jj h) (𝓝 0) ↔ ∃ N, ∀ x m, Box b N x → (x, nat (N + 1) * comb b m) ∈ S :=
  mem_comap.trans (h.nhds S)

theorem jj_diagonal_eq_iota (h : IsAdeles b ι ε) (x : E) : jj h (x, x) = ι x := by
  show ε * ι x + (1 + -ε) * ι x = ι x
  ring

theorem jj_one_zero_eq_epsilon (h : IsAdeles b ι ε) : jj h (1, 0) = ε := by
  show ε * ι 1 + (1 + -ε) * ι 0 = ε
  have : ι 1 = 1 := h.map_one
  simp [this, zero h]

theorem core (uq : RamanujanBridge.St_uniq) (ad : RamanujanBridge.St_ad) : RamanujanBridge.AdelesUnique := by
  intro E T _ _ _ d b ι ε h
  have := cz h.ring
  have := fd h.span
  have nf : NumberField E := {}
  have h' := (ad E).2 d b h.span
  obtain ⟨Φ, i, e⟩ := uq (E × E) T (Ad E) (jj h) (jj h') h.toIsTop h'.toIsTop h.dense h'.dense
    (Filter.ext fun S => (mem h S).trans (mem h' S).symm)
  exact ⟨nf, Φ, i, fun x => by rw [← jj_diagonal_eq_iota h, e, jj_diagonal_eq_iota], by rw [← jj_one_zero_eq_epsilon h', ← e, jj_one_zero_eq_epsilon]⟩

theorem main : RamanujanBridge.St_uniq → RamanujanBridge.St_ad → RamanujanBridge.AdelesUnique := core

end GeneralLinearForms.RamanujanBridge.AdelesUniqueness
