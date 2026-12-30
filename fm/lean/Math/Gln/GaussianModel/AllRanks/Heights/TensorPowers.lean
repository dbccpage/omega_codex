import Gln.GaussianModel.AllRanks.Theta.ApproximateTheta

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω L : Lin} [Tensor Ω] [World L] {Λ : ℝ} {α : Type*} [Fintype α]

theorem InvertibleMatrixClass.exists_pow_comp (a b : Auto Ω) : ∀ l : ℕ, ∃ c d : Auto Ω, matrixClass c = matrixClass a ^ l ∧ matrixClass d = matrixClass b ^ l ∧ matrixClass (c * d) = matrixClass (a * b) ^ l
  | 0 => ⟨1, 1, by simp⟩
  | l + 1 => by
    obtain ⟨c, d, e, f, h⟩ := exists_pow_comp a b l
    obtain ⟨S, s, oc, od⟩ := Site.exists_large ((eventually_on c.1.graph).and (eventually_on d.1.graph))
    obtain ⟨T, t, oa, ob⟩ := Site.exists_large ((eventually_on a.1.graph).and (eventually_on b.1.graph))
    obtain ⟨g, j⟩ := Site.exists_disjoint t s
    have i {x y : Auto Ω} (u : On S x.1.graph) (v : On T y.1.graph) : Indep x.1.graph (Auto.copy g y).1.graph :=
      Auto.graph_copy g y ▸ On.indep u (On.image v g) j
    refine ⟨c * Auto.copy g a, d * Auto.copy g b, by rw [matrixClass_mul_of_indep (i oc oa), e, matrixClass_copy, pow_succ], by rw [matrixClass_mul_of_indep (i od ob), f, matrixClass_copy, pow_succ], ?_⟩
    rw [(Auto.commute (i od oa)).symm.mul_mul_mul_comm, ← map_mul, matrixClass_mul_of_indep (i (Auto.mul_mem oc od) (Auto.mul_mem oa ob)), h, matrixClass_copy, pow_succ]

theorem InvertibleMatrixClass.tilt_pow_comp (p : 0 ≤ Λ) (a b : Auto L) (l : ℕ) (X Y : InvertibleMatrixClass L) :
    (matrixClass (a * b) ^ l * (X * Y)).tilt Λ ≤ (matrixClass a ^ l * X).tilt Λ + (matrixClass b ^ l * Y).tilt Λ := by
  obtain ⟨c, d, e, f, h⟩ := exists_pow_comp a b l
  rw [← e, ← f, ← h]; exact tilt_le_add p Size.comp_mul

theorem relDisc_point_pow [Complete Ω] {N : SubField Ω} (x : Maass.PPoint N L) {Θ : Auto Ω} (m : N Θ.1.graph) (a : Auto L) (l : ℕ) (Y : InvertibleMatrixClass L) :
    relDisc (x (matrixClass Θ ^ l).graph) Y ≤ l * dist a.1.graph (x Θ.1.graph) + disc (matrixClass a ^ l) Y := by
  have mem {F : Auto Ω} {l : ℕ} (e : matrixClass F = matrixClass Θ ^ l) : N F.1.graph := InvertibleMatrixClass.over_matrixClass_iff.1 (e ▸ (InvertibleMatrixClass.over_matrixClass_iff.2 m).pow l)
  obtain ⟨F, c, e, f, d⟩ : ∃ (F : Auto Ω) (c : Auto L), matrixClass F = matrixClass Θ ^ l ∧ matrixClass c = matrixClass a ^ l ∧ dist c.1.graph (x F.1.graph) ≤ l * dist a.1.graph (x Θ.1.graph) := by
    induction l with
    | zero => exact ⟨1, 1, rfl, rfl, by rw [Auto.graph_one, Auto.graph_one, x.map_relOfMat]; simp⟩
    | succ l ih =>
      obtain ⟨F, c, e, f, d⟩ := ih
      obtain ⟨S, s, oF, oc⟩ := Site.exists_large ((eventually_on F.1.graph).and (eventually_on c.1.graph))
      obtain ⟨T, t, oΘ, oa⟩ := Site.exists_large ((eventually_on Θ.1.graph).and (eventually_on a.1.graph))
      obtain ⟨g, j⟩ := Site.exists_disjoint t s
      refine ⟨F * Auto.copy g Θ, c * Auto.copy g a, ?_, ?_, ?_⟩
      · rw [matrixClass_mul_of_indep (Auto.graph_copy g Θ ▸ On.indep oF (On.image oΘ g) j), e, matrixClass_copy, pow_succ]
      · rw [matrixClass_mul_of_indep (Auto.graph_copy g a ▸ On.indep oc (On.image oa g) j), f, matrixClass_copy, pow_succ]
      grw [Theta.dist_point_mul x (mem e) (mem (l := 1) (by simp)), d, Auto.graph_copy, Auto.graph_copy, x.map_perm g m, Emb.dist_eq, Nat.cast_succ, add_one_mul]
  obtain ⟨g, h⟩ := InvertibleMatrixClass.exists_perm F
  grw [← e, ← h, x.map_perm g (mem e), relDisc_perm, relDisc_le _ c, d, f]

theorem Auto.exists_mix {Q : Partition Ω α} {a : α → Auto Ω} (o : ∀ i, Q.Off (a i).1.graph) : ∃ m : Auto Ω, m.1.graph = Q.mix fun i => (a i).1.graph :=
  exists_graph <| by constructor <;> simp [← Q.mix_map _ o, ← Q.mix_comap, (graphIso _).kernel, (graphIso _).target]

theorem InvertibleMatrixClass.tilt_mix {Q : Partition L α} {a : α → Auto L} {m : Auto L} (p : 0 ≤ Λ) (q : Q.In Neutral) (o : ∀ i, Q.Off (a i).1.graph)
    (e : m.1.graph = Q.mix fun i => (a i).1.graph) (X : InvertibleMatrixClass L) : (matrixClass m * X).tilt Λ = ∑ i, rk (Q i) * (matrixClass (a i) * X).tilt Λ := by
  obtain ⟨S, s, om, h⟩ := Site.exists_large ((eventually_on m.1.graph).and (Filter.eventually_all.2 fun i => (eventually_on (Q i)).and (eventually_on (a i).1.graph)))
  obtain ⟨x, ox, rfl⟩ := X.exists_off s
  have off : Q.Off x.1.graph := fun i => .symm ⟨S, (h i).1, ox⟩
  simp only [← matrixClass_mul_of_indep ⟨S, om, ox⟩, ← matrixClass_mul_of_indep ⟨S, (h _).2, ox⟩, tilt_matrixClass]
  rw [← tiltHt_mix p q fun i => Auto.mul_mem (o i) off]
  simp only [Auto.graph_mul, relComp, relSymm]
  rw [Q.mix_map _ fun i => Q.Off.inf (Q.Off.comap off) (Q.Off.comap (Q.Off.comap (o i)))]
  simp only [Q.mix_inf, Q.mix_comap, Q.mix_const off, e]

end Grand
