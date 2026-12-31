import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
noncomputable section
open Filter Topology IsLocalRing
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Model
variable {J : Type} [Fintype J] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)}
  {H H' : Matrix J J ℂ} {θ f f' g G : (J → ℂ) → ℂ} {x y z t : J → ℂ} {m n N : ℕ}

theorem isInt_zero : IsInt ι L H 0 := ⟨zero_mem _, by simp [normalisedValue]⟩
theorem isInt_one : IsInt ι L (0 • H) 1 := by rw [zero_smul]; exact ⟨one_mem_theta, by simp [normalisedValue]⟩
theorem isInt_mul (h : IsInt ι L (m • H) f) (k : IsInt ι L (n • H) g) : IsInt ι L ((m + n) • H) (f * g) :=
  add_smul m n H ▸ h.mul k
theorem isInt_prod {Q : Type} {u : Q → (J → ℂ) → ℂ} (h : ∀ q, IsInt ι L H (u q)) (s : Finset Q) :
    IsInt ι L (s.card • H) (∏ q ∈ s, u q) := by
  induction s using Finset.cons_induction with
  | empty => exact isInt_one
  | cons a s _ ih => rw [Finset.prod_cons, Finset.card_cons, succ_nsmul']; exact (h a).mul ih
theorem shift_prod' {Q : Type} (u : Q → (J → ℂ) → ℂ) (s : Finset Q) :
    shift (s.card • H) t (∏ q ∈ s, u q) = ∏ q ∈ s, shift H t (u q) := by
  induction s using Finset.cons_induction with
  | empty => ext; simp [shift_apply]
  | cons a s _ ih => rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, succ_nsmul', shift_mul, ih]

def sc (N : ℕ) (f : (J → ℂ) → ℂ) (z : J → ℂ) : ℂ := f (N • z)

theorem shift_sc : shift (N ^ 2 • H) t (sc N f) = sc N (shift H (N • t) f) := by
  ext z
  simp only [sc, shift_apply, herm_nsmul, herm_nsmul_left, herm_nsmul_right, smul_add]
  congr 2; push_cast; ring
theorem normalizedValue_sc_eq_smul : normalisedValue (N ^ 2 • H) (sc N f) x = normalisedValue H f (N • x) := by
  rw [normalizedValue_eq_shift_zero, shift_sc, sc, smul_zero, normalizedValue_eq_shift_zero]

theorem isInt_sc (h : IsInt ι L H f) (N : ℕ) : IsInt ι L (N ^ 2 • H) (sc N f) := by
  refine ⟨⟨fun z => (h.mem.1 _).comp (f := fun z => N • z) ?_, fun a ha => ?_⟩, fun x ⟨m, hm, e⟩ => ?_⟩
  · exact (N • ContinuousLinearMap.id ℂ (J → ℂ)).analyticAt z
  · rw [shift_sc, h.mem.2 _ (nsmul_mem ha N)]
  · rw [normalizedValue_sc_eq_smul]; exact h.le _ ⟨m, hm, by rw [smul_comm]; exact nsmul_mem e N⟩

theorem isInt_neg (h : IsInt ι L H f) : IsInt ι L H fun z => f (-z) :=
  ⟨⟨fun _ => (h.mem.1 _).comp analyticAt_id.neg, fun a ha => funext fun z => by
    simpa [shift_apply, add_comm] using congrFun (h.mem.2 _ (neg_mem ha)) (-z)⟩,
    fun x hx => by simpa [normalisedValue] using h.le _ (neg_mem_tors hx)⟩

theorem shift_add' (h : IsPol L H) (hN : N ≠ 0) (hx : N • x ∈ L) (hy : N • y ∈ L) :
    shift (N ^ 2 • H) x (shift (N ^ 2 • H) y f) = shift (N ^ 2 • H) (x + y) f := by
  have : phase (N ^ 2 • H) x y = 1 := by
    rw [← h.phase_eq_one hx hy, phase, phase, herm_nsmul, herm_nsmul_left, herm_nsmul_right, sq, Nat.cast_mul,
      mul_assoc (N : ℂ)]
  rw [shift_shift (h.nsmul (pow_ne_zero 2 hN)).pos.1, this, one_smul]

theorem analytic_shift (h : ∀ z, AnalyticAt ℂ f z) (z) : AnalyticAt ℂ (shift H t f) z := by
  have : AnalyticAt ℂ (fun z => herm H z t) z := Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) i).analyticAt z).mul analyticAt_const
  exact ((analyticAt_const.mul this).add analyticAt_const).neg.cexp.mul
    ((h _).comp (analyticAt_id.add analyticAt_const))

theorem norm_map_normalisedValue_shift (h : IsPol L H) (ht : t ∈ tors L) (hx : x ∈ tors L) :
    ‖ι (normalisedValue H (shift H t f) x)‖ = ‖ι (normalisedValue H f (x + t))‖ := by
  rw [normalizedValue_shift h.pos.1, map_mul, norm_mul, h.norm_phase hx ht, one_mul]

theorem isInt_shift (h : IsPol L H) (hN : N ≠ 0) (ht : N • t ∈ L) (hf : IsInt ι L (N ^ 2 • H) f) :
    IsInt ι L (N ^ 2 • H) (shift (N ^ 2 • H) t f) := by
  refine ⟨⟨analytic_shift hf.mem.1, fun a ha => ?_⟩, fun x hx => ?_⟩
  · rw [shift_add' h hN (nsmul_mem ha N) ht, add_comm, ← shift_add' h hN ht (nsmul_mem ha N), hf.mem.2 a ha]
  · rw [norm_map_normalisedValue_shift (h.nsmul (pow_ne_zero 2 hN)) ⟨N, hN, ht⟩ hx]; exact hf.le _ (add_mem_tors hx ⟨N, hN, ht⟩)

theorem exists_norm (hl : IsLat L) (hN : N ≠ 0) : ∃ (Q : Type) (_ : Fintype Q) (t : Q → J → ℂ),
    (∃ d, Fintype.card Q = N ^ d) ∧ (∃ q, t q ∈ L) ∧ (∀ q, N • t q ∈ L) ∧ ∀ H g, IsPol L H → IsInt ι L (N ^ 2 • H) g →
      ∃ f, IsInt ι L (Fintype.card Q • H) f ∧ sc N f = ∏ q, shift (N ^ 2 • H) (t q) g := by
  have := hl.discrete
  have : NeZero N := ⟨hN⟩
  obtain ⟨Q, _, _, r, hr, hd, hk⟩ : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (r : L →+ Q),
      Function.Surjective r ∧ (∃ d, Nat.card Q = N ^ d) ∧ ∀ l, r l = 0 → ∃ l' : L, N • l' = l :=
    ⟨ModN L N, inferInstance, .ofFinite _, ModN.mkQ N, Submodule.mkQ_surjective _, ⟨_, ModN.natCard_eq _ _⟩, fun l h => by
      simpa using (Submodule.Quotient.mk_eq_zero _).1 h⟩
  choose s hs using hr
  let d : (J → ℂ) →L[ℂ] J → ℂ := (N : ℂ)⁻¹ • .id ℂ _
  have e z : N • d z = z := by rw [← Nat.cast_smul_eq_nsmul ℂ]; exact smul_inv_smul₀ (by simpa) z
  have m (l : L) : N • d l ∈ L := by rw [e]; exact l.2
  have k (l) (h : r l = 0) : d l ∈ L := by
    obtain ⟨l, rfl⟩ := hk l h
    rw [AddSubmonoidClass.coe_nsmul, map_nsmul]; exact m l
  refine ⟨Q, ‹_›, fun q => d (s q), by simpa using hd, ⟨0, k _ (hs 0)⟩, fun q => m _, fun H g h hg => ?_⟩
  have hF := isInt_prod (fun q => isInt_shift h hN (m (s q)) hg) .univ
  set F := ∏ q, shift (N ^ 2 • H) (d (s q)) g with eF
  have inv (l : L) : shift (Fintype.card Q • N ^ 2 • H) (d l) F = F := by
    rw [eF, ← Finset.card_univ, shift_prod']
    refine Fintype.prod_equiv (.addLeft (r l)) _ _ fun q => ?_
    conv_rhs => rw [← hg.mem.2 _ (k (l + s q - s (r l + q)) (by simp [hs]))]
    rw [shift_add' h hN (m _) (m _), shift_add' h hN (m _) (m _)]
    congr 2; simp
  have e' : sc N (F ∘ d) = F := funext fun z => by rw [sc, Function.comp, map_nsmul, e]
  rw [smul_comm] at inv hF
  refine ⟨F ∘ d, ⟨⟨fun z => (hF.mem.1 _).comp (d.analyticAt z), fun l hl => funext fun z => ?_⟩, fun x ⟨n, hn, hx⟩ => ?_⟩, e'⟩
  · have := congrFun (inv ⟨l, hl⟩) (d z)
    rwa [← e', shift_sc, sc, sc, e, e] at this
  · have := hF.le (d x) ⟨n * N, mul_ne_zero hn hN, by rwa [mul_smul, e]⟩
    rwa [← e', normalizedValue_sc_eq_smul, e] at this

theorem pair_mem (h : f ∈ theta L H) (h' : f' ∈ theta L H) (y) : (fun z => f (z + y) * f' (z + -y)) ∈ theta L (2 • H) := by
  refine ⟨fun z => ((h.1 _).comp (analyticAt_id.add analyticAt_const)).mul
    ((h'.1 _).comp (analyticAt_id.add analyticAt_const)), fun a ha => funext fun z => ?_⟩
  conv_rhs => rw [← h.2 a ha, ← h'.2 a ha]
  simp only [shift_apply, add_right_comm z a, herm_nsmul, herm_add_left, herm_neg_left]
  conv_rhs => rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem isInt_pair (hH : IsPol L H) (h : IsInt ι L H f) (h' : IsInt ι L H f') (ht : t ∈ tors L) :
    IsInt ι L (2 • H) fun y => normalisedValue (2 • H) (fun z => f (z + y) * f' (z + -y)) t := by
  refine ⟨?_, fun x hx => ?_⟩
  · convert Submodule.smul_mem _ (normalisedValue (2 • H) 1 t) (pair_mem h.mem (isInt_neg h').mem t) using 1
    ext y; simp [normalisedValue, add_comm]
  · refine le_of_eq_of_le (congrArg (‖ι ·‖) ?_)
      ((complexPadicIntegers ι).mul_mem (h.le _ (add_mem_tors ht hx)) (h'.le _ (add_mem_tors ht (neg_mem_tors hx))))
    simp only [normalisedValue, herm_nsmul, herm_add_left, herm_neg_left, herm_add_right, herm_neg_right]
    conv_rhs => rw [mul_mul_mul_comm, ← Complex.exp_add]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

end ArtinSoluble.Z.K.Model
