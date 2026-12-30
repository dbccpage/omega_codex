import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem nf_cl_le {y : X.Q} {H : Subgroup X.Q} (c : IsClosed (H : Set X.Q)) (h : y ∈ H) :
    (Subgroup.zpowers y).topologicalClosure ≤ H :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) c

theorem nf_mem (y : X.Q) : y ∈ (Subgroup.zpowers y).topologicalClosure :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)

theorem nf_map (φ : X.Q →* X.Q) (hφ : Continuous φ) {y z : X.Q} (h : z ∈ (Subgroup.zpowers y).topologicalClosure) :
    φ z ∈ (Subgroup.zpowers (φ y)).topologicalClosure :=
  nf_cl_le (H := ((Subgroup.zpowers (φ y)).topologicalClosure).comap φ)
    ((Subgroup.isClosed_topologicalClosure _).preimage hφ) (nf_mem (φ y)) h

theorem continuous_kappa₃ (e : X.E) : Continuous (X.κ e) :=
  X.con.2.2.comp (continuous_const.prodMk continuous_id)

theorem nf_conj (s : X.Q) {y z : X.Q} (h : z ∈ (Subgroup.zpowers y).topologicalClosure) :
    s * z * s⁻¹ ∈ (Subgroup.zpowers (s * y * s⁻¹)).topologicalClosure :=
  nf_map (MulAut.conj s).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h

theorem nf_comm {x a b : X.Q} (ha : a ∈ (Subgroup.zpowers x).topologicalClosure)
    (hb : b ∈ (Subgroup.zpowers x).topologicalClosure) : a * b = b * a := by
  letI := (Subgroup.zpowers x).commGroupTopologicalClosure fun c d => Subtype.ext <| by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 c.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 d.2
    simp only [Subgroup.coe_mul, ← hm, ← hn]
    exact (Commute.zpow_zpow_self x m n).eq
  exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : (Subgroup.zpowers x).topologicalClosure) ⟨b, hb⟩)

def nfC (x : X.Q) (k : ℕ) : Subgroup X.Q := (Subgroup.zpowers (x ^ p ^ k)).topologicalClosure

theorem pow_pow_mem_powerFiltration (x : X.Q) (k : ℕ) : x ^ p ^ k ∈ nfC x k := nf_mem _

theorem isClosed_powerFiltration (x : X.Q) (k : ℕ) : IsClosed (nfC x k : Set X.Q) := Subgroup.isClosed_topologicalClosure _

theorem powerFiltration_le_closure_zpowers (x : X.Q) (k : ℕ) : nfC x k ≤ (Subgroup.zpowers x).topologicalClosure :=
  nf_cl_le (Subgroup.isClosed_topologicalClosure _) (Subgroup.pow_mem _ (nf_mem x) _)

theorem powerFiltration_antitone₂ (x : X.Q) {k l : ℕ} (h : k ≤ l) : nfC x l ≤ nfC x k :=
  nf_cl_le (isClosed_powerFiltration x k) (by
    rw [show x ^ p ^ l = (x ^ p ^ k) ^ p ^ (l - k) by rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' h]]
    exact Subgroup.pow_mem _ (pow_pow_mem_powerFiltration x k) _)

theorem powerFiltration_zero (x : X.Q) : nfC x 0 = (Subgroup.zpowers x).topologicalClosure := by simp [nfC]

theorem nf_pow {x b : X.Q} {m : ℕ} (hb : b ∈ nfC x m) (n : ℕ) : b ^ p ^ n ∈ nfC x (m + n) := by
  let H : Subgroup X.Q :=
    { carrier := {b | b ∈ nfC x m ∧ b ^ p ^ n ∈ nfC x (m + n)}
      mul_mem' := fun {a b} ha hb => ⟨(nfC x m).mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (nf_comm (powerFiltration_le_closure_zpowers x m ha.1) (powerFiltration_le_closure_zpowers x m hb.1))]
        exact (nfC x (m + n)).mul_mem ha.2 hb.2⟩
      one_mem' := ⟨(nfC x m).one_mem, by rw [one_pow]; exact (nfC x _).one_mem⟩
      inv_mem' := fun {a} ha => ⟨(nfC x m).inv_mem ha.1, by rw [inv_pow]; exact (nfC x _).inv_mem ha.2⟩ }
  have c : IsClosed (H : Set X.Q) := (isClosed_powerFiltration x m).inter ((isClosed_powerFiltration x (m + n)).preimage (continuous_pow _))
  exact (nf_cl_le c ⟨pow_pow_mem_powerFiltration x m, by rw [← pow_mul, ← pow_add]; exact pow_pow_mem_powerFiltration x _⟩ hb).2

end ProPGrothendieck.SurfaceGroupOuterActions
