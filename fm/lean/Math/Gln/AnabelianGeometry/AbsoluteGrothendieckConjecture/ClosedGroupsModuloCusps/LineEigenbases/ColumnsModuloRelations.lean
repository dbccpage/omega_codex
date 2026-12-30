import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.IntegralRootPolynomial

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open Matrix AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
noncomputable section
variable {O O' : Type} [CommRing O] [CommRing O'] {R f : ℕ}

def spanSupIdealColumns (ρ : Fin f → Fin R → O) (J : Ideal O) : Submodule O (Fin R → O) :=
  Submodule.span O (Set.range ρ) ⊔ Submodule.pi Set.univ fun _ => J

theorem mem_spanSupIdealColumns_iff {ρ : Fin f → Fin R → O} {J : Ideal O} {v : Fin R → O} :
    v ∈ spanSupIdealColumns ρ J ↔ ∃ q : Fin f → O, ∀ r, (v - ∑ k, q k • ρ k) r ∈ J := by
  rw [spanSupIdealColumns, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, z, hz, rfl⟩
    obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hx
    exact ⟨q, fun r => by rw [add_sub_cancel_left]; exact hz r trivial⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun O).mpr ⟨q, rfl⟩, _, fun r _ => hq r, add_sub_cancel _ _⟩

theorem relation_mem_spanSupIdealColumns (ρ : Fin f → Fin R → O) (J : Ideal O) (k : Fin f) : ρ k ∈ spanSupIdealColumns ρ J :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)

theorem S_J (ρ : Fin f → Fin R → O) {J : Ideal O} {v : Fin R → O} (hv : ∀ r, v r ∈ J) : v ∈ spanSupIdealColumns ρ J :=
  Submodule.mem_sup_right fun r _ => hv r

theorem spanSupIdealColumns_mono (ρ : Fin f → Fin R → O) {J J' : Ideal O} (h : J ≤ J') : spanSupIdealColumns ρ J ≤ spanSupIdealColumns ρ J' :=
  sup_le_sup_left (Submodule.pi_mono fun _ _ => h) _

theorem smul_mem_spanSupIdealColumns {ρ : Fin f → Fin R → O} {J J' : Ideal O} {g : O} (hg : ∀ b ∈ J, g * b ∈ J') {v : Fin R → O}
    (hv : v ∈ spanSupIdealColumns ρ J) : g • v ∈ spanSupIdealColumns ρ J' := by
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  rw [smul_add]
  exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hx)) (S_J ρ fun r => hg _ (hz r trivial))

theorem map_mem_spanSupIdealColumns (π : O →+* O') {ρ : Fin f → Fin R → O} {J : Ideal O} {J' : Ideal O'} (hJ : ∀ g ∈ J, π g ∈ J')
    {v : Fin R → O} (hv : v ∈ spanSupIdealColumns ρ J) : (fun r => π (v r)) ∈ spanSupIdealColumns (fun k r => π (ρ k r)) J' := by
  obtain ⟨q, hq⟩ := mem_spanSupIdealColumns_iff.mp hv
  refine mem_spanSupIdealColumns_iff.mpr ⟨fun k => π (q k), fun r => ?_⟩
  simpa [Finset.sum_apply] using hJ _ (hq r)

def correctedConnection (E : O → O) (T : Matrix (Fin R) (Fin R) O) (la : O) (d y v : Fin R → O) : Fin R → O :=
  fun r => E (v r) + (T *ᵥ v) r + la * v r - (d ⬝ᵥ v) * y r

variable {E : O → O} {T : Matrix (Fin R) (Fin R) O} {la : O} {d y : Fin R → O}

theorem correctedConnection_add (ha : ∀ a b, E (a + b) = E a + E b) (u v : Fin R → O) :
    correctedConnection E T la d y (u + v) = correctedConnection E T la d y u + correctedConnection E T la d y v := by
  funext r
  simp only [correctedConnection, Pi.add_apply, ha, mulVec_add, dotProduct_add]
  ring

theorem correctedConnection_smul (hm : ∀ a b, E (a * b) = E a * b + a * E b) (g : O) (v : Fin R → O) :
    correctedConnection E T la d y (g • v) = E g • v + g • correctedConnection E T la d y v := by
  funext r
  simp only [correctedConnection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm, mulVec_smul, dotProduct_smul]
  ring

theorem correctedConnection_zero (ha : ∀ a b, E (a + b) = E a + E b) : correctedConnection E T la d y 0 = 0 := by
  have := correctedConnection_add (T := T) (la := la) (d := d) (y := y) ha 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem D_S (ha : ∀ a b, E (a + b) = E a + E b) (hm : ∀ a b, E (a * b) = E a * b + a * E b)
    {ρ : Fin f → Fin R → O} (hρ : ∀ k, ∃ μ : O, correctedConnection E T la d y (ρ k) = μ • ρ k) {J : Ideal O}
    (hJ : ∀ g ∈ J, E g ∈ J) {v : Fin R → O} (hv : v ∈ spanSupIdealColumns ρ J) : correctedConnection E T la d y v ∈ spanSupIdealColumns ρ J := by
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  rw [correctedConnection_add ha]
  refine add_mem ?_ (S_J ρ fun r => ?_)
  · clear hv
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨μ, e⟩ := hρ k
      rw [e]
      exact Submodule.smul_mem _ _ (relation_mem_spanSupIdealColumns ρ J k)
    | zero => rw [correctedConnection_zero ha]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [correctedConnection_add ha]; exact add_mem h1 h2
    | smul c x h0 h1 =>
      rw [correctedConnection_smul hm]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left h0)) (Submodule.smul_mem _ _ h1)
  · have h1 : ∀ i, z i ∈ J := fun i => hz i trivial
    have h2 : ∀ a : Fin R → O, a ⬝ᵥ z ∈ J := fun a => sum_mem fun i _ => J.mul_mem_left _ (h1 i)
    exact sub_mem (add_mem (add_mem (hJ _ (h1 r)) (h2 _)) (J.mul_mem_left _ (h1 r))) (J.mul_mem_right _ (h2 d))

theorem map_correctedConnection (π : O →+* O') {E' : O' → O'} (hE : ∀ g, π (E g) = E' (π g)) (v : Fin R → O) :
    (fun r => π (correctedConnection E T la d y v r)) =
      correctedConnection E' (T.map π) (π la) (fun r => π (d r)) (fun r => π (y r)) fun r => π (v r) := by
  funext r
  simp [correctedConnection, hE, mulVec, dotProduct]

theorem mem_of_sub_sum_eigenvectors_mem {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A : Module.End K V) (S : Submodule K V)
    (hA : ∀ x ∈ S, A x ∈ S) {q : ℕ} (v : Fin q → V) (w : Fin q → ℤ) (hv : ∀ l, A (v l) - (w l : K) • v l ∈ S)
    (b : Fin q → K) (x : V) (hx : x - ∑ l, b l • v l ∈ S) : x ∈ k1_Kl A S hA := by
  rw [← sub_add_cancel x (∑ l, b l • v l)]
  refine add_mem ⟨∅, by simpa [integerRootPolynomial] using hx⟩ (sum_mem fun l _ => Submodule.smul_mem _ _ ⟨{w l}, ?_⟩)
  rw [← Finset.insert_empty, aeval_integerRootPolynomial_insert A _ _ (Finset.notMem_empty _)]
  simpa only [integerRootPolynomial, Finset.prod_empty, map_one, Module.End.one_apply] using hv l

theorem exists_sub_sum_mem_spanSupIdealColumns_succ {ρ : Fin f → Fin R → O} (J : ℕ → Ideal O) (hJ : ∀ j, ∀ a ∈ J (j + 1), ∀ b ∈ J 1, a * b ∈ J (j + 1 + 1))
    {q : ℕ} (v : Fin q → Fin R → O) (h0 : ∀ x, ∃ b : Fin q → O, x - ∑ l, b l • v l ∈ spanSupIdealColumns ρ (J 1)) (j : ℕ)
    (x : Fin R → O) : ∃ b : Fin q → O, x - ∑ l, b l • v l ∈ spanSupIdealColumns ρ (J (j + 1)) := by
  induction j with
  | zero => exact h0 x
  | succ j ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.mp hb
    choose c hc using fun r => h0 (Pi.single r 1)
    refine ⟨fun l => b l + ∑ r, z r * c r l, ?_⟩
    have e2 : z = ∑ r, z r • (Pi.single r 1 : Fin R → O) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    have e3 : x - ∑ l, (b l + ∑ r, z r * c r l) • v l =
        u + ∑ r, z r • ((Pi.single r 1 : Fin R → O) - ∑ l, c r l • v l) := by
      simp only [add_smul, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib, ← e2, Finset.smul_sum,
        Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm, ← sub_sub, ← e, add_sub_assoc]
    rw [e3]
    exact add_mem (Submodule.mem_sup_left hu) (sum_mem fun r _ => smul_mem_spanSupIdealColumns (hJ j _ (hz r trivial)) (hc r))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
