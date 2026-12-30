import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelExtension.IntegralMatrixLattice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.BlockIntegralLattice
open ArtinSoluble.L.Op (IsLattice away Witt Good Cut)

section prodFun
variable {p : ℕ} [Fact p.Prime] {k D : Type} [Field k] [AddCommGroup D] [Module k D] {ι : Type} [Fintype ι] [DecidableEq ι]
  (e : Module.Basis ι k D) (ψ : ι → k → ℤ)

theorem repr_add_smul' (x : D) (y : k) (i₀ i : ι) : e.repr (x + y • e i₀) i = e.repr x i + if i = i₀ then y else 0 := by
  simp [Finsupp.single_apply, eq_comm]

theorem prodFun_add_smul' (x : D) (y : k) (i₀ : ι) :
    ArtinAllFieldsProofs.GammaKernelAssembly.prodFun p e ψ (x + y • e i₀) =
      ((ψ i₀ (e.repr x i₀ + y) : ℤ) : Witt p) * ∏ i ∈ Finset.univ.erase i₀, ((ψ i (e.repr x i) : ℤ) : Witt p) := by
  rw [ArtinAllFieldsProofs.GammaKernelAssembly.prodFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), repr_add_smul', if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [repr_add_smul', if_neg (Finset.ne_of_mem_erase hi), add_zero]

theorem kill_top' {𝔠 : Cut p} {f : k → ℤ} (h : Good 𝔠 (∅ : Set (Submodule k k)) f) :
    ArtinSoluble.L.Op.Kill 𝔠.c (⊤ : Submodule k k) f := by
  have := h.kill ∅ (Set.empty_subset _) (by simp)
  simpa using this

end prodFun

variable {p : ℕ} [Fact p.Prime] {k V D W ι : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup D] [Module k D]
  [AddCommGroup W] [Module k W] [Fintype ι]
  (Ψ : V ≃ₗ[k] D × W) (e : Module.Basis ι k D) (Λ₀ : AddSubgroup W) (ψ : ι → k → ℤ)

variable (p) in
def phi (x : V) : Witt p :=
  ArtinAllFieldsProofs.GammaKernelAssembly.prodFun p e ψ (Ψ x).1 * (away p Λ₀ : Set W).indicator (fun _ => (1 : Witt p)) (Ψ x).2

def bigLat (M : ι → AddSubgroup k) : AddSubgroup V :=
  ((cLat e M).prod Λ₀).comap Ψ.toAddEquiv.toAddMonoidHom

theorem isLattice_bigLat (hΛ : IsLattice Λ₀) {M : ι → AddSubgroup k} (hM : ∀ i, IsLattice (M i)) :
    IsLattice (bigLat Ψ e Λ₀ M) :=
  isLattice_comap _ (isLattice_prod (isLattice_cLat e hM) hΛ)

theorem mem_away_bigLat {M : ι → AddSubgroup k} {m : ℕ} {x : V} :
    x ∈ away m (bigLat Ψ e Λ₀ M) ↔ (∀ i, e.repr (Ψ x).1 i ∈ away m (M i)) ∧ (Ψ x).2 ∈ away m Λ₀ := by
  rw [bigLat, mem_away_comap, mem_away_prod, mem_away_cLat]
  rfl

theorem phi_eq_zero_of (x : V) (i : ι) (h : ψ i (e.repr (Ψ x).1 i) = 0) : phi p Ψ e Λ₀ ψ x = 0 := by
  rw [phi, ArtinAllFieldsProofs.GammaKernelAssembly.prodFun, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, Int.cast_zero]), zero_mul]

theorem phi_eq_zero_of_notMem (x : V) (h : (Ψ x).2 ∉ away p Λ₀) : phi p Ψ e Λ₀ ψ x = 0 := by
  rw [phi, Set.indicator_of_notMem (by simpa using h), mul_zero]

theorem good_phi (𝔠 : Cut p) (hΛ : IsLattice Λ₀) (hψ : ∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (ψ i))
    (U : Submodule k V) (i₀ : ι) (h₀ : ∀ u ∈ U, e.repr (Ψ u).1 i₀ = 0) (i₁ : ι) (h₁ : Ψ.symm (e i₁, 0) ∈ U) :
    Good 𝔠 {U} (phi p Ψ e Λ₀ ψ) := by
  classical
  have hmiss : ArtinSoluble.L.Op.Miss 𝔠.d U (phi p Ψ e Λ₀ ψ) := by
    choose M hM hm using fun i => (hψ i).origin
    refine ⟨bigLat Ψ e Λ₀ M, isLattice_bigLat Ψ e Λ₀ hΛ hM, fun u hu t ht => ?_⟩
    obtain ⟨h1, -⟩ := (mem_away_bigLat Ψ e Λ₀).1 ht
    refine phi_eq_zero_of Ψ e Λ₀ ψ _ i₀ ?_
    rw [map_add, Prod.fst_add, map_add, Finsupp.add_apply, h₀ u hu]
    exact hm i₀ 0 (Submodule.zero_mem _) _ (h1 i₀)
  have hkill : ArtinSoluble.L.Op.Kill 𝔠.c U (phi p Ψ e Λ₀ ψ) := by
    have hk : ArtinSoluble.L.Op.Kill 𝔠.c (⊤ : Submodule k k) (ψ i₁) := kill_top' (hψ i₁)
    obtain ⟨r, n, u, hu, hs⟩ := hk
    set E := Ψ.symm (e i₁, 0) with hEdef
    have hE (x : V) (y : k) : Ψ (x + y • E) = ((Ψ x).1 + y • e i₁, (Ψ x).2) := by
      rw [map_add, map_smul, hEdef, LinearEquiv.apply_symm_apply]
      ext <;> simp
    have hphi (x : V) (y : k) : phi p Ψ e Λ₀ ψ (x + y • E) = ((ψ i₁ (e.repr (Ψ x).1 i₁ + y) : ℤ) : Witt p) *
        ((∏ i ∈ Finset.univ.erase i₁, ((ψ i (e.repr (Ψ x).1 i) : ℤ) : Witt p)) *
          (away p Λ₀ : Set W).indicator (fun _ => (1 : Witt p)) (Ψ x).2) := by
      rw [phi, hE, prodFun_add_smul', mul_assoc]
    refine ⟨r, n, fun m => u m • E, fun m => ⟨U.smul_mem _ h₁, fun x => ?_⟩, fun x => ?_⟩
    · have e1 : 𝔠.c ^ r • (u m • E) = (𝔠.c ^ r • u m) • E := by
        rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_eq_mul]
      rw [e1, hphi, (hu m).2, phi, ArtinAllFieldsProofs.GammaKernelAssembly.prodFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁), mul_assoc]
    · have e1 (a : Fin n → Fin (𝔠.c ^ r)) : ∑ m, (a m : ℕ) • (u m • E) = (∑ m, (a m : ℕ) • u m) • E := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_eq_mul]
      simp only [e1, hphi]
      rw [← Finset.sum_mul, ← Int.cast_sum, hs, Int.cast_zero, zero_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · choose M hM hs using fun i => (hψ i).tame.supp
    refine ⟨bigLat Ψ e Λ₀ M, isLattice_bigLat Ψ e Λ₀ hΛ hM, fun x hx => (mem_away_bigLat Ψ e Λ₀).2 ⟨fun i => ?_, ?_⟩⟩
    · exact hs i _ fun h0 => hx (phi_eq_zero_of Ψ e Λ₀ ψ x i h0)
    · by_contra h
      exact hx (phi_eq_zero_of_notMem Ψ e Λ₀ ψ x h)
  · choose M hM hper using fun i => (hψ i).tame.per
    refine ⟨bigLat Ψ e Λ₀ M, isLattice_bigLat Ψ e Λ₀ hΛ hM, fun t ht x => ?_⟩
    obtain ⟨h1, h2⟩ := (mem_away_bigLat Ψ e Λ₀).1 ht
    simp only [phi, map_add, Prod.fst_add, Prod.snd_add]
    congr 1
    · unfold ArtinAllFieldsProofs.GammaKernelAssembly.prodFun
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_add, Finsupp.add_apply, hper i _ (h1 i)]
    · simp only [Set.indicator_apply, SetLike.mem_coe, add_mem_cancel_right h2]
  · obtain ⟨L, hL, h⟩ := hmiss
    refine ⟨L, hL, fun u hu a ha => h u ?_ a ha⟩
    rw [Submodule.mem_bot] at hu
    rw [hu]; exact U.zero_mem
  · intro U' hU'
    rw [Set.mem_singleton_iff] at hU'
    rw [hU']; exact hmiss
  · intro 𝒯 h𝒯 _
    have hle : U ≤ sInf 𝒯 := le_sInf fun T hT => by rw [Set.mem_singleton_iff.1 (h𝒯 hT)]
    obtain ⟨r, n, u, hu, hs⟩ := hkill
    exact ⟨r, n, u, fun m => ⟨hle (hu m).1, (hu m).2⟩, hs⟩

end ArtinAllFieldsProofs.BlockIntegralLattice
