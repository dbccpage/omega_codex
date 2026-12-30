import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.ArithmeticLattices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.Voronoi
noncomputable section
open NumberField MulAction Pointwise Filter
open ArtinSoluble.L.Op.FiniteDomination (Lat RyshkovPolyhedron finite_short le_tr)
namespace ArtinAllFields.Ch.PD.ArithmeticLattices
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Δ : Subgroup (GeneralLinearOver K N)} {Λ : Submodule ℤ (Fin N → K)}

theorem lat (f : Λ.FG) (h : Full Λ) (s : ∀ a : 𝓞 K, ∀ v ∈ Λ, (a : K) • v ∈ Λ) : Lat Λ := by
  obtain ⟨m, m0, k⟩ := full_std.den f
  refine ⟨⟨f, top_unique fun v _ => ?_⟩, s, h, m, mod_cast m0, fun v hv i => by simpa using mem_std.1 (k v hv) i⟩
  obtain ⟨n, n0, k⟩ := h v
  rw [← Nat.cast_smul_eq_nsmul ℚ] at k
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n0)).1 (Submodule.subset_span k)

variable (K N) in
theorem siegel (R : ℝ) : ∃ (D : Set (Fin N → K)) (E : Set (Submodule ℤ (Fin N → K))), D.Finite ∧ E.Finite ∧ ∀ Λ, Lat Λ → ∀ Q ∈ RyshkovPolyhedron Λ,
    (∀ i, Pi.single i 1 ∈ Λ ∧ Q (Pi.single i 1) ≤ R) → Λ ∈ E ∧ ∀ v ∈ Λ, Q v ≤ R → v ∈ D := by
  obtain ⟨n, b, _, -, e⟩ := (lat (Λ := std K N) fg_std full_std fun a v hv => mem_std.2 fun i => IsIntegral.mul a.2 (mem_std.1 hv i)).basis 0 0
  choose c c0 hc using fun j => le_tr (b j)
  obtain ⟨B, B0, BR, hB⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop R).and (eventually_all.2 fun j => eventually_ge_atTop (c j * ∑ _ : Fin N, R)))).exists
  have le : B ≤ 4 ^ Fintype.card (Fin n) * B := le_mul_of_one_le_left B0 (one_le_pow₀ (by simp))
  obtain ⟨D, f, k⟩ := finite_short b (4 ^ Fintype.card (Fin n) * B)
  refine ⟨D, _, f, full_std.between (Submodule.fg_span f), fun Λ L Q h fr => ?_⟩
  have s : std K N ≤ Λ := fun v hv => by
    rw [pi_eq_sum_univ' v]; exact sum_mem fun i _ => L.smul ⟨_, mem_std.1 hv i⟩ _ (fr i).1
  have hb (j) : b j ∈ Λ ∧ Q (b j) ≤ B := ⟨s (e j).1,
    (hc j Q h.1).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (fr i).2) (c0 j).le).trans (hB j))⟩
  have k := k Λ L Q h fun j => ⟨(hb j).1, (hb j).2.trans le⟩
  refine ⟨⟨s, fun v hv => ?_⟩, fun v hv l => k v hv (by linarith)⟩
  obtain ⟨l, hl, r⟩ := h.1.round (Λ := Λ ⊓ .span ℤ D) B0 b
    (fun j => ⟨⟨(hb j).1, Submodule.subset_span (k _ (hb j).1 ((hb j).2.trans le))⟩, (hb j).2⟩) v
  exact (Submodule.sub_mem_iff_left _ hl.2).1 (Submodule.subset_span (k _ (sub_mem hv hl.1) r))

theorem exists_frame {S : Set (Fin N → K)} (h : Submodule.span K S = ⊤) : ∃ g : GeneralLinearOver K N, ∀ i, g • Pi.single i 1 ∈ S := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin N) K (Fin N → K), ∀ i, b i ∈ S :=
    let e := Module.Basis.ofSpan h.ge
    ⟨e.reindex (e.indexEquiv (Pi.basisFun K _)), fun i => Module.Basis.ofSpan_subset h.ge ⟨_, (e.reindex_apply _ i).symm⟩⟩
  have := (Pi.basisFun K _).invertibleToMatrix b
  refine ⟨unitOfInvertible ((Pi.basisFun K _).toMatrix b), fun i => ?_⟩
  convert hb i using 1
  ext; simp [Units.smul_def, Module.Basis.toMatrix_apply]

theorem frames (n : IsNeat Δ) (L : IsLat Δ Λ) (F : CoordSubspace K N) (R : ℝ) : ∃ T : Set (GeneralLinearOver K N), T.Finite ∧ ∀ Q ∈ RyshkovPolyhedron Λ,
    Submodule.span K {v | v ∈ Λ ∧ Q v ≤ R} = ⊤ → ∀ S ⊆ {v | v ∈ Λ ∧ Q v ≤ R}, .span K S = F →
      ∃ γ ∈ Δ ⊓ par F, ∃ t ∈ T, ∀ i, Q (γ⁻¹ • t • Pi.single i 1) ≤ R := by
  obtain ⟨D, E, fD, fE, k⟩ := siegel K N R
  let H := stabilizer (GeneralLinearOver K N) Λ ⊓ par F
  have : (Δ.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) (n.arith.trans (arith L.fg L.full).symm).1.relIndex_ne_zero⟩
  let φ (g : GeneralLinearOver K N) := g⁻¹ • (Λ, F)
  refine ⟨_, (Set.finite_range fun u : H ⧸ Δ.subgroupOf H => u.out.1⁻¹).mul ((fE.prod (fD.finite_subsets.image (Submodule.span K))).image (Function.invFun φ)),
    fun Q h top S hS e => ?_⟩
  obtain ⟨g, hg⟩ := exists_frame top
  have m {v} : v ∈ g⁻¹ • Λ ↔ g • v ∈ Λ := by rw [mem_smul, inv_inv]
  obtain ⟨a, b⟩ := k (g⁻¹ • Λ) (lat (fg_smul L.fg _) (Full.smul L.full _) fun a v hv => by rw [m, smul_comm]; exact L.smul a _ (m.1 hv)) _
    ⟨h.1.move g, fun v hv v0 => h.2 _ (m.1 hv) ((smul_ne_zero_iff_ne g).2 v0)⟩ fun i => (hg i).imp_left m.2
  have r : (Function.invFun φ (φ g) * g⁻¹) • (Λ, F) = (Λ, F) := by
    rw [mul_smul, smul_eq_iff_eq_inv_smul]; exact (Function.invFun_eq (f := φ) ⟨g, rfl⟩).symm
  obtain ⟨x, hx⟩ : ∃ x : H, x.1 = Function.invFun φ (φ g) * g⁻¹ := ⟨⟨Function.invFun φ (φ g) * g⁻¹, congrArg Prod.fst r, congrArg Prod.snd r⟩, rfl⟩
  let u : H ⧸ Δ.subgroupOf H := x
  refine ⟨(u.out⁻¹ * x).1, ⟨Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' u)), (u.out⁻¹ * x).2.2⟩, _,
    Set.mul_mem_mul ⟨u, rfl⟩ ⟨φ g, ⟨a, g⁻¹ • S, ?_, by rw [← Submodule.smul_span, e]; rfl⟩, rfl⟩, fun i => by simpa [hx, mul_smul] using (hg i).2⟩
  rintro _ ⟨v, hv, rfl⟩
  exact b _ (by simpa only [m, ← Units.smul_def, smul_inv_smul] using (hS hv).1) (by simpa only [← Units.smul_def, smul_inv_smul] using (hS hv).2)

end ArtinAllFields.Ch.PD.ArithmeticLattices
