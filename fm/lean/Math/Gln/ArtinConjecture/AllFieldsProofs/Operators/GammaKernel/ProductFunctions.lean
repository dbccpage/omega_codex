import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GammaKernelAssembly
open ArtinSoluble.L.Op (Witt Good Cut)

variable {p : ℕ} [Fact p.Prime] {k V : Type} [Field k] [AddCommGroup V] [Module k V]

variable (p) in
noncomputable def prodFun {ι : Type} [Fintype ι] (e : Module.Basis ι k V) (ψ : ι → k → ℤ) (x : V) : Witt p :=
  ∏ i, ((ψ i (e.repr x i) : ℤ) : Witt p)

def NodeGoodProd : Prop := ∀ {p : ℕ} [Fact p.Prime] {k V : Type} [Field k] [AddCommGroup V] [Module k V] {d : ℕ} (𝔠 : Cut p)
  (e : Module.Basis (Fin d) k V) (ψ : Fin d → k → ℤ), (∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (ψ i)) →
  ∀ T : Set (Fin d), T ≠ .univ → Good 𝔠 {Submodule.span k (e '' T)} (prodFun p e ψ)


section lattice
variable {d : ℕ} (e : Module.Basis (Fin d) k V)

noncomputable def coordLat (L : Fin d → AddSubgroup k) : AddSubgroup V :=
  ⨅ i, (L i).comap ((e.coord i).toAddMonoidHom)

theorem mem_coordLat {L : Fin d → AddSubgroup k} {x : V} : x ∈ coordLat e L ↔ ∀ i, e.repr x i ∈ L i := by
  simp [coordLat, AddSubgroup.mem_iInf]

theorem mem_away_coordLat {L : Fin d → AddSubgroup k} {m : ℕ} {x : V} :
    x ∈ ArtinSoluble.L.Op.away m (coordLat e L) ↔ ∀ i, e.repr x i ∈ ArtinSoluble.L.Op.away m (L i) := by
  constructor
  · rintro ⟨n, h⟩ i
    exact ⟨n, by simpa [map_nsmul] using (mem_coordLat e).1 h i⟩
  · intro h
    choose n hn using h
    refine ⟨∑ i, n i, (mem_coordLat e).2 fun i => ?_⟩
    have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have : m ^ (∑ j, n j) = m ^ (∑ j, n j - n i) * m ^ n i := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [map_nsmul, Finsupp.smul_apply, this, mul_smul]
    exact nsmul_mem (hn i) _

theorem isLattice_coordLat {L : Fin d → AddSubgroup k} (h : ∀ i, ArtinSoluble.L.Op.IsLattice (L i)) :
    ArtinSoluble.L.Op.IsLattice (coordLat e L) := by
  classical
  choose S hS using fun i => (h i).fg
  let f : Fin d → k →+ V := fun i => (LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (e i)).toAddMonoidHom
  let G : Finset V := Finset.univ.biUnion fun i => (S i).image (f i)
  have le1 : AddSubgroup.closure (G : Set V) ≤ coordLat e L := by
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [G, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true] at hx
    obtain ⟨i, y, hy, rfl⟩ := hx
    refine (mem_coordLat e).2 fun j => ?_
    simp only [f, LinearMap.toAddMonoidHom_coe, LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs
    · rename_i hij; subst hij; rw [← hS _, mul_one]; exact AddSubgroup.subset_closure hy
    · simp
  have le2 : coordLat e L ≤ AddSubgroup.closure (G : Set V) := by
    intro x hx
    rw [← e.sum_repr x]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    have hi : e.repr x i ∈ AddSubgroup.closure (S i : Set k) := (hS i).symm ▸ (mem_coordLat e).1 hx i
    have : (AddSubgroup.closure (S i : Set k)).map (f i) ≤ AddSubgroup.closure (G : Set V) := by
      rw [AddMonoidHom.map_closure]
      refine AddSubgroup.closure_mono ?_
      rintro _ ⟨y, hy, rfl⟩
      simp only [G, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true]
      exact ⟨i, y, hy, rfl⟩
    exact this ⟨_, hi, rfl⟩
  refine ⟨⟨G, le_antisymm le1 le2⟩, fun x => ?_⟩
  choose n hn0 hn using fun i => (h i).full (e.repr x i)
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => hn0 i, (mem_coordLat e).2 fun i => ?_⟩
  rw [map_nsmul, Finsupp.smul_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm, mul_smul]
  exact nsmul_mem (hn i) _

end lattice

section good
variable {d : ℕ} {𝔠 : Cut p} (e : Module.Basis (Fin d) k V) (ψ : Fin d → k → ℤ)

theorem repr_add_smul (x : V) (y : k) (i₀ i : Fin d) : e.repr (x + y • e i₀) i = e.repr x i + if i = i₀ then y else 0 := by
  simp [Finsupp.single_apply, eq_comm]

theorem prodFun_add_smul (x : V) (y : k) (i₀ : Fin d) :
    prodFun p e ψ (x + y • e i₀) = ((ψ i₀ (e.repr x i₀ + y) : ℤ) : Witt p) * ∏ i ∈ Finset.univ.erase i₀, ((ψ i (e.repr x i) : ℤ) : Witt p) := by
  rw [prodFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), repr_add_smul, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [repr_add_smul, if_neg (Finset.ne_of_mem_erase hi), add_zero]

theorem repr_span_eq_zero {T : Set (Fin d)} {i : Fin d} (hi : i ∉ T) {u : V} (hu : u ∈ Submodule.span k (e '' T)) : e.repr u i = 0 := by
  have : Submodule.span k (e '' T) ≤ LinearMap.ker (e.coord i) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [this]
  exact this hu

variable {ψ} (hψ : ∀ i, Good 𝔠 (∅ : Set (Submodule k k)) (ψ i))
include hψ

theorem kill_top (i : Fin d) : ArtinSoluble.L.Op.Kill 𝔠.c (⊤ : Submodule k k) (ψ i) := by
  have := (hψ i).kill ∅ (Set.empty_subset _) (by simp)
  simpa using this

theorem prodFun_kill {W' : Submodule k V} (i₀ : Fin d) (h : e i₀ ∈ W') : ArtinSoluble.L.Op.Kill 𝔠.c W' (prodFun p e ψ) := by
  obtain ⟨r, n, u, hu, hs⟩ := kill_top hψ i₀
  refine ⟨r, n, fun m => u m • e i₀, fun m => ⟨W'.smul_mem _ h, fun x => ?_⟩, fun x => ?_⟩
  · have e1 : 𝔠.c ^ r • (u m • e i₀) = (𝔠.c ^ r • u m) • e i₀ := by
      rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_eq_mul]
    rw [e1, prodFun_add_smul, (hu m).2, prodFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  · have e1 (a : Fin n → Fin (𝔠.c ^ r)) : ∑ m, (a m : ℕ) • (u m • e i₀) = (∑ m, (a m : ℕ) • u m) • e i₀ := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k, smul_smul, smul_eq_mul]
    simp only [e1, prodFun_add_smul]
    rw [← Finset.sum_mul, ← Int.cast_sum, hs, Int.cast_zero, zero_mul]

theorem good_prodFun (T : Set (Fin d)) (hT : T ≠ .univ) : Good 𝔠 {Submodule.span k (e '' T)} (prodFun p e ψ) := by
  obtain ⟨i₁, hi₁⟩ := (Set.ne_univ_iff_exists_notMem T).1 hT
  have fac (x : V) (i : Fin d) (h : ψ i (e.repr x i) = 0) : prodFun p e ψ x = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, Int.cast_zero])
  obtain ⟨Lm, hLm, hm⟩ := (hψ i₁).origin
  have miss0 (a : V) (ha : a ∈ ArtinSoluble.L.Op.away 𝔠.d (coordLat e fun _ => Lm)) (u : V) (hu : e.repr u i₁ = 0) :
      prodFun p e ψ (u + a) = 0 := by
    refine fac _ i₁ ?_
    rw [map_add, Finsupp.add_apply, hu]
    exact hm 0 (zero_mem _) _ ((mem_away_coordLat e).1 ha i₁)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · choose L hL hs using fun i => (hψ i).tame.supp
    refine ⟨coordLat e L, isLattice_coordLat e hL, fun x hx => (mem_away_coordLat e).2 fun i => hs i _ fun h0 => hx (fac x i h0)⟩
  · choose L hL hper using fun i => (hψ i).tame.per
    refine ⟨coordLat e L, isLattice_coordLat e hL, fun a ha x => ?_⟩
    simp only [prodFun, map_add, Finsupp.add_apply]
    exact Finset.prod_congr rfl fun i _ => by rw [hper i _ ((mem_away_coordLat e).1 ha i)]
  · refine ⟨coordLat e fun _ => Lm, isLattice_coordLat e fun _ => hLm, fun u hu a ha => ?_⟩
    rw [Submodule.mem_bot] at hu
    exact miss0 a ha u (by rw [hu, map_zero, Finsupp.zero_apply])
  · rintro U rfl
    exact ⟨coordLat e fun _ => Lm, isLattice_coordLat e fun _ => hLm, fun u hu a ha => miss0 a ha u (repr_span_eq_zero e hi₁ hu)⟩
  · intro 𝒯 h𝒯 hne
    rcases Set.subset_singleton_iff_eq.1 h𝒯 with rfl | rfl
    · rw [sInf_empty]; exact prodFun_kill e hψ i₁ Submodule.mem_top
    · rw [sInf_singleton] at hne ⊢
      obtain ⟨i₀, h₀⟩ : T.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hne (by rw [h, Set.image_empty, Submodule.span_empty])
      exact prodFun_kill e hψ i₀ (Submodule.subset_span ⟨i₀, h₀, rfl⟩)

end good

theorem nodeGoodProd : NodeGoodProd := fun _ e _ hψ T hT => good_prodFun e hψ T hT

end ArtinAllFieldsProofs.GammaKernelAssembly
