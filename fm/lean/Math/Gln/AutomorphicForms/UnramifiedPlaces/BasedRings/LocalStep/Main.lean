import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.LocalStep.SmallSingularPart
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.LocalStep.IdealApproximation
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace P
variable {D : BasedRingWithPoints n} {L : D.Lat n} {K : Finset (Fin n)} {a b : Fin n} {M : ℕ}
def emb (γ y : K.erase a → Fin M) : WeightLattice n := ∑ i, ((y i : ℤ) - γ i) • (e1 i.1 - e1 a)
theorem emb_inj (γ : K.erase a → Fin M) : Function.Injective (emb γ) := fun y z h => funext fun i => by
  simpa [emb, e1, Pi.single_apply, Finset.ne_of_mem_erase i.2, Subtype.coe_inj, Fin.val_inj] using congrFun h i
theorem emb_admissible (u : a ∈ K) (γ y : K.erase a → Fin M) {r : ℕ} (h : n * M + 1 ≤ r) : IsAdmissibleWeight₃ K r (-1) (emb γ y - e1 a) := by
  refine ⟨fun j z => by simp [emb, e1, (ne_of_mem_of_not_mem u z).symm, fun i : K.erase a => (ne_of_mem_of_not_mem (Finset.mem_of_mem_erase i.2) z).symm], fun j => ?_, ?_⟩
  · have : |emb γ y j| ≤ n * M := by
      rw [emb, Finset.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M : ℤ) fun i _ => ?_).trans ?_)
      · have := (y i).2; have := (γ i).2
        simp only [e1, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, abs_le]; split_ifs <;> omega
      · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]; gcongr; exact card_finset_fin_le _
    have h : ((n * M + 1 : ℕ) : ℤ) ≤ r := by exact_mod_cast h
    simp only [e1, Pi.sub_apply, Pi.single_apply, abs_le] at *; push_cast at h; split_ifs <;> omega
  · simp only [emb, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]; simp [e1, ← Finset.mul_sum]
theorem emb_up (u : a ∈ K) (γ : K.erase a → Fin (M + 1)) (x) (ψ : WeightLattice n → ℝ) : ψ (emb γ (cs x)) + ∑ i, ψ (emb γ (up x i)) = ∑ i ∈ K, ψ (emb γ (cs x) - e1 a + e1 i) := by
  rw [← Finset.add_sum_erase _ _ u, sub_add_cancel, ← Finset.sum_coe_sort (K.erase a)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg ψ ?_)
  simp [emb, up_val, cs, add_sub_right_comm _ (ite _ _ _), add_smul, Finset.sum_add_distrib]; abel
theorem near2 (u : a ∈ K) {θ : ℝ} (p : 0 < θ) : ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (r₀ : ℕ) (f : Y → WeightLattice n) (s : X → Y) (γ : Y) (c : X → ℝ) (q : Y → ℝ), Function.Injective f ∧ f γ = 0 ∧
    (∀ y r, r₀ + 1 ≤ r → IsAdmissibleWeight₃ K r (-1) (f y - e1 a)) ∧ ∑ y, q y ^ 2 ≤ θ ∧ ∀ ψ : WeightLattice n → ℝ, ψ (f γ) = ∑ y, q y * ψ (f y) + ∑ x, c x * ∑ i ∈ K, ψ (f (s x) - e1 a + e1 i) := by
  obtain ⟨M, γ, c, q, s, h⟩ := near (K.erase a) p
  exact ⟨_, _, _, _, _, emb γ, cs, γ, c, q, emb_inj γ, by simp [emb], fun y _ => emb_admissible u γ y, s, fun ψ => by simpa only [emb_up u] using h fun y => ψ (emb γ y)⟩
theorem loc (R : Rho D L) (u : a ∈ K) (v : b ∉ K) : ∀ᶠ r : ℕ in atTop, ∀ σ μ, bx μ (r + 2) ⊆ DeepChamber σ r → Need L.BlockWeights₅ μ K b r → μ ∈ L.BlockWeights₅ := by
  obtain ⟨c₀, p₀, lb⟩ := R.lb
  obtain ⟨τ, rfl⟩ : ∃ τ, c₀ = 10 * τ := ⟨c₀ / 10, by ring⟩
  have p : 0 < τ := by linarith
  obtain ⟨X, Y, _, _, M, f, cs, γ, c, q, inj, e0, ok, s, h⟩ := near2 u (sq_pos_of_pos p)
  have sm : ∀ A m : ℝ, 0 < m → ∀ᶠ e in 𝓝[>] (0 : ℝ), A * e < m := fun A m k => ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero A)).eventually_lt_const k |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨η, h1, p1⟩ := ((sm (∑ x, |c x|) τ p).and self_mem_nhdsWithin).exists
  obtain ⟨e, h2, h3, h4, h5, p2⟩ := ((sm (Fintype.card Y) 1 one_pos).and ((sm (5 * n ^ 2) 1 one_pos).and ((sm (4 * n ^ 2) _ (sq_pos_of_pos p1)).and ((sm 1 τ p).and self_mem_nhdsWithin)))).exists
  obtain ⟨g, F⟩ := R.far p2
  rw [mul_assoc] at h3 h4
  filter_upwards [eventually_ge_atTop g, eventually_ge_atTop (M + 1)] with r r1 r2 σ μ C N
  replace C : bx μ (r + 2) ⊆ DeepChamber σ g := fun x m i j l => by have := C m i j l; omega
  obtain ⟨U, ⟨w, hw⟩, k⟩ := blk F h3 p2.le C N u v (by omega)
  have u1 : D.ip U U = 1 := by rcases hw with rfl | rfl <;> simp [nn, D.inner_basis_basis]
  have u2 := R.pN.2 U
  have u3 := R.pG.2 (L.Ψ U)
  have u4 := R.N1_eq U U
  rw [u1] at u4; push_cast at u4
  have m := fun y => ch C (β := f y) fun j => by simpa using (bd (ok y r r2).2.1 a a j).2.1
  have b1 := bessel R.pG (v := fun y => L.j (tm (μ + f y))) (u := L.Ψ U) (fun i j => by simpa [inj.eq_iff] using F σ _ (m i) _ (m j)) h2.le (by linarith) p s
  have b2 := h fun y => R.G (L.j (tm (μ + y))) (L.Ψ U) - if y = 0 then 1 else 0
  have b3 : ∑ x, c x * R.N1 (SubsetElement L μ K (f (cs x) - e1 a)) U ≤ (∑ x, |c x|) * η := (Finset.sum_le_sum fun x _ => (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
    (abs_le_of_sq_le_sq ((R.pN.cs _ _).trans ((mul_le_of_le_one_right (R.pN.2 _) (by linarith)).trans ((ovS F h3 p2.le C N (ok _ r r2)).1.2.2.trans h4.le))) p1.le) (abs_nonneg _)))).trans_eq (Finset.sum_mul _ _ _).symm
  have b4 := (abs_le_of_sq_le_sq' ((Finset.single_le_sum (f := fun y => q y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ γ)).trans s) p.le).2
  have b5 : ∀ x, ∑ i ∈ K, (R.G (L.j (tm (μ + (f (cs x) - e1 a + e1 i)))) (L.Ψ U) - if f (cs x) - e1 a + e1 i = 0 then 1 else 0) = -R.N1 (SubsetElement L μ K (f (cs x) - e1 a)) U := fun x => by
    rw [R.N1_eq, k _ (ok _ r r2), (ovS F h3 p2.le C N (ok _ r r2)).1.1, map_sum R.G, AddMonoidHom.finsetSum_apply, Finset.sum_sub_distrib]; push_cast; ring
  simp only [b5] at b2
  simp only [← e0, inj.eq_iff, if_true, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] at b2
  have b6 := abs_le.1 (F σ _ (m γ) _ (m γ))
  rw [e0, add_zero] at b2 b6
  have z : L.Ψ U = L.j (tm μ) := sub_eq_zero.1 (by_contra fun z => by
    have := lb _ z
    rw [← R.G_eq] at this
    simp only [map_sub, AddMonoidHom.sub_apply, R.pG.1 (L.Ψ U) (L.j _), if_true] at this b6
    linarith)
  exact ⟨w, hw.imp (fun e => by rw [← e, z]) fun e => by rw [← z, e, map_neg, neg_neg]⟩
theorem tr1 {t : D.A} {c x : WeightLattice n} (h : ∀ u, ∃ v, t * D.b u = D.b v) (k : L.Ψ t = tm c) : x ∈ L.BlockWeights₅ → x + c ∈ L.BlockWeights₅ := fun ⟨u, m⟩ => (h u).imp fun v e => by
  rw [← e, map_mul, add_comm, monomial_add_weight, ← k, L.j_psi_mul]; exact m.imp (congrArg _) fun m => by rw [m, mul_neg]
end P
theorem lp : BasedRingSecondStatement := fun n D L R ⟨ω, _, o, k⟩ σ big => by
  obtain ⟨r, h⟩ := (eventually_all.2 fun K => eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun u : PLift (a ∈ K ∧ b ∉ K) => P.loc R u.1.1 u.1.2).exists
  refine P.geo (fun a m => ⟨P.tr1 o k m, sub_eq_add_neg a 1 ▸ P.tr1 (t := D.s ω) (fun u => ?_) (by rw [L.gn.2.1, k, bar_monomial₂]) m⟩) (fun K a b μ u v => h K a b ⟨u, v⟩ σ μ) big
  obtain ⟨v, e⟩ := D.du u
  obtain ⟨w, f⟩ := o v
  exact (D.du w).imp fun _ z => by rw [← z, ← f, map_mul, ← e, D.ss]
end UnramifiedPlaces.BasedRingRigidity
